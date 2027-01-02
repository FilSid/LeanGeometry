// Resolved .ilean references are evidence of use, not proof-term dependencies.
use crate::db::{Db, Result, Rows};
use std::collections::{BTreeMap, BTreeSet, HashMap};

// Apply the same strict import boundary to both voters and candidates. UNION
// tracks at most two states per module. Lean loads private dependencies
// only along an unbroken chain of `import all` edges from the client.
// See Lean.Environment.importModulesCore. ?1 is empty for unrestricted use.
const IMPORTS: &str = "
    WITH RECURSIVE reachable(fid,all_deps) AS (
        SELECT f.id,i.all_deps FROM imp i JOIN file f ON f.mod=i.dst
        WHERE i.fid=(SELECT id FROM file WHERE mod=?1)
        UNION
        SELECT f.id,a.all_deps AND i.all_deps FROM reachable a
        JOIN imp i ON i.fid=a.fid JOIN file f ON f.mod=i.dst
        WHERE a.all_deps OR NOT i.private
    ) INSERT OR IGNORE INTO temp.allowed SELECT fid FROM reachable";

fn slots(n: usize) -> String {
    vec!["?"; n].join(",")
}

fn words(name: &str) -> BTreeSet<String> {
    crate::split(name.rsplit('.').next().unwrap())
        .split(|c: char| !c.is_alphanumeric())
        .filter(|s| s.chars().count() >= 3)
        .map(str::to_lowercase)
        .collect()
}

#[derive(Default)]
struct Support {
    rare_defs: f64,
    lemma_votes: f64,
    shared: Option<String>,
    weight: f64,
    count: usize,
    via: Option<String>,
    used_by: Option<String>,
}

impl Support {
    fn evidence(&self, module: &str) -> String {
        if let Some(name) = &self.via {
            format!("via={name}")
        } else if let Some(name) = &self.shared {
            format!("shared={name}")
        } else if let Some(name) = &self.used_by {
            format!("used_by={name}")
        } else {
            format!("import={module}")
        }
    }

    fn score(
        &self,
        unexplained: usize,
        width: usize,
        matched: usize,
        extra: usize,
        best_vote: f64,
    ) -> f64 {
        let ln = |n: usize| (n as f64).ln_1p();
        // Distinguish callers that use the same lemmas from those that
        // merely mention a common type. A single dominant caller matters.
        let votes = 0.5 * ln(self.count)
            + 1.25 * self.lemma_votes.ln_1p()
            + if best_vote > 0. {
                self.weight / best_vote
            } else {
                0.
            };
        let coverage = 2. * self.rare_defs.ln_1p() - 1.5 * ln(unexplained);
        let fresh = if self.count == 0 && self.used_by.is_none() {
            0.5
        } else {
            0.
        };
        votes + coverage + fresh + 0.5 * (ln(matched) - ln(extra) - ln(width))
    }
}

// Fetch indexed signatures only for requests with a goal. This is a point
// lookup on the same FTS5 row as find, without a second index or a Lean call.
fn signature(enabled: bool) -> &'static str {
    if enabled {
        "(SELECT sig FROM ft WHERE rowid=((d.fid<<32)+d.line))"
    } else {
        "''"
    }
}

pub fn suggest(
    db: &Db,
    seeds: &[String],
    at: Option<&str>,
    goal: Option<&str>,
    hypotheses: &str,
    n: usize,
) -> Result<Rows> {
    let module = at.unwrap_or("");
    if at.is_some()
        && db
            .q("SELECT 1 FROM file WHERE mod=?", &[module])?
            .is_empty()
    {
        return Err(format!("unknown module: {module}"));
    }
    // This read-only connection serves one request. Resolve the import
    // diamond once, then reuse it for seed inference, callers and votes.
    db.exec("CREATE TEMP TABLE allowed(fid INTEGER PRIMARY KEY)")?;
    if at.is_some() {
        db.q(IMPORTS, &[module])?;
    }
    let inferred;
    let seeds = if seeds.is_empty() {
        inferred = crate::goal::infer(db, goal.unwrap_or_default(), hypotheses)?;
        &inferred
    } else {
        seeds
    };
    // Only use seeds actually resolved in the requested import closure.
    let mut args = vec![module];
    args.extend(seeds.iter().map(String::as_str));
    let known = db.q(
        &format!(
            "SELECT s.name,f.mod,{} FROM node s JOIN decl d ON d.id=s.id JOIN file f ON f.id=d.fid
      WHERE (?1='' OR d.fid IN allowed) AND s.name IN ({}) AND d.kind IN ('def','lemma')",
            signature(goal.is_some()),
            slots(seeds.len())
        ),
        &args,
    )?;
    let inputs: BTreeSet<_> = known.iter().map(|r| r[0].as_str()).collect();
    if inputs.is_empty() {
        eprintln!("no indexed seeds in scope, use fully qualified names");
        return Ok(vec![]);
    }
    let query = goal.map(|g| crate::goal::Goal::new(g, hypotheses, &known));
    let seed_modules: BTreeSet<_> = known.iter().map(|r| r[1].as_str()).collect();
    let direct = db.q(
        "SELECT i.dst FROM imp i JOIN file f ON f.id=i.fid JOIN file p ON p.mod=i.dst
                       WHERE f.mod=?",
        &[module],
    )?;
    let missing = direct
        .iter()
        .filter(|r| !seed_modules.contains(r[0].as_str()))
        .count();
    let vocabulary: BTreeSet<_> = inputs.iter().flat_map(|s| words(s)).collect();
    let mut args = vec![module];
    args.extend(inputs.iter().copied());

    // Bound the expensive scoring pass for very broad upstream symbols.
    // Compute frequencies only after the import filter. Postings count only
    // once per seed and caller. Keep the strongest shared inputs first.
    let rows = db.q(
        &format!(
            "WITH
       postings AS MATERIALIZED (
         SELECT e.src,e.dst FROM node s CROSS JOIN edge e ON e.dst=s.id
         CROSS JOIN decl d ON d.id=e.src AND d.fid=e.fid
         WHERE (?1='' OR e.fid IN allowed) AND s.name IN ({}) AND d.kind IN ('lemma','def')),
       counts AS MATERIALIZED (SELECT dst,count(*) df FROM postings GROUP BY dst),
       shortlist AS MATERIALIZED (
         SELECT p.src FROM postings p JOIN counts c ON c.dst=p.dst
         JOIN node v ON v.id=p.src GROUP BY p.src
         ORDER BY sum(1.0/c.df) DESC, v.name LIMIT 1024)
       SELECT s.name,sd.kind,v.name,d.kind,
         (SELECT count(*) FROM edge r INDEXED BY caller JOIN decl t ON t.id=r.dst
          WHERE r.src=p.src AND r.fid=d.fid AND t.kind IN ('lemma','def')),c.df
       FROM postings p JOIN shortlist h ON p.src=h.src JOIN counts c ON c.dst=p.dst
       JOIN node s ON s.id=p.dst JOIN decl sd ON sd.id=p.dst
       JOIN decl d ON d.id=p.src JOIN node v ON v.id=p.src
       ORDER BY s.name",
            slots(inputs.len())
        ),
        &args,
    )?;
    let mut support: BTreeMap<&str, Support> = BTreeMap::new();
    let mut weights = HashMap::new();
    for r in &rows {
        let w = 1.0 / r[5].parse::<f64>().unwrap().sqrt();
        let degree = r[4].parse::<f64>().map_err(|_| "invalid degree")?;
        let voter = weights.entry(r[2].as_str()).or_insert((0.0, degree, 0.0));
        voter.0 += w;
        if r[1] == "lemma" {
            voter.2 += w;
        }
        if r[3] == "lemma" && !inputs.contains(r[2].as_str()) {
            let item = support.entry(&r[2]).or_default();
            if r[1] == "def" {
                item.rare_defs += w;
            }
            item.shared.get_or_insert_with(|| r[0].clone());
        }
    }
    let mut top: Vec<_> = weights
        .into_iter()
        .map(|(name, (w, d, lemmas))| (name, w / (1.0 + d).sqrt(), lemmas))
        .collect();
    top.sort_unstable_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(b.0)));
    top.truncate(32);

    // Consult both the nearest neighbors and the given inputs. Never use
    // edges of the module being completed as votes or candidates.
    let mut voters: BTreeSet<_> = inputs.clone();
    voters.extend(top.iter().map(|x| x.0));
    let mut args = vec![module];
    args.extend(voters);
    let edges = db.q(
        &format!(
            "SELECT v.name,y.name FROM node v CROSS JOIN decl src ON src.id=v.id
      CROSS JOIN edge e INDEXED BY caller ON e.src=v.id AND e.fid=src.fid
      CROSS JOIN decl d ON d.id=e.dst CROSS JOIN node y ON y.id=d.id
      WHERE (?1='' OR d.fid IN allowed) AND v.name IN ({}) AND d.kind='lemma'
      ORDER BY v.name",
            slots(args.len() - 1)
        ),
        &args,
    )?;
    let mut adjacent = HashMap::<_, Vec<_>>::new();
    for r in &edges {
        if inputs.contains(r[1].as_str()) {
            continue;
        }
        adjacent
            .entry(r[0].as_str())
            .or_default()
            .push(r[1].as_str());
        if inputs.contains(r[0].as_str()) {
            support
                .entry(&r[1])
                .or_default()
                .used_by
                .get_or_insert_with(|| r[0].clone());
        }
    }
    for (name, weight, lemmas) in top {
        if let Some(ys) = adjacent.get(name) {
            for y in ys {
                let item = support.entry(y).or_default();
                item.count += 1;
                item.lemma_votes += lemmas;
                item.weight += weight * weight;
                item.via.get_or_insert_with(|| name.to_owned());
            }
        }
    }
    let mut args = vec![module];
    args.extend(inputs.iter().copied());
    args.extend(support.keys().copied());
    let best_vote = support.values().map(|x| x.weight).fold(0.0, f64::max);
    let sql = format!(
        "WITH direct AS (
        SELECT f.id,i.all_deps FROM imp i JOIN file f ON f.mod=i.dst
        WHERE i.fid=(SELECT id FROM file WHERE mod=?1)),
      seeds AS MATERIALIZED (
        SELECT d.id,d.fid FROM node n JOIN decl d ON d.id=n.id WHERE n.name IN ({})),
      explained AS MATERIALIZED (
        SELECT id FROM seeds UNION SELECT e.dst FROM seeds s CROSS JOIN edge e INDEXED BY caller
        ON e.src=s.id AND e.fid=s.fid),
      near AS (SELECT f.id FROM direct a JOIN imp i ON i.fid=a.id
        JOIN file f ON f.mod=i.dst WHERE a.all_deps OR NOT i.private),
      pool AS (SELECT id FROM node WHERE name IN ({})
        UNION SELECT id FROM decl WHERE fid IN (SELECT id FROM direct) AND kind='lemma'),
      widths AS MATERIALIZED (
        SELECT fid,count(*) AS width FROM decl WHERE kind='lemma'
          AND fid IN (SELECT d.fid FROM pool p JOIN decl d ON d.id=p.id) GROUP BY fid)
      SELECT y.name,f.path,d.line,f.mod,CASE WHEN d.fid IN (SELECT id FROM direct) THEN 1 WHEN d.fid IN near THEN 0.5 ELSE 0 END,
        w.width,
        (SELECT count(*) FROM edge e INDEXED BY caller JOIN decl t ON t.id=e.dst WHERE e.src=d.id AND e.fid=d.fid AND t.kind='def'
         AND e.dst NOT IN (SELECT id FROM explained)),{}
      FROM pool p CROSS JOIN decl d ON d.id=p.id CROSS JOIN node y ON y.id=p.id
      CROSS JOIN file f ON f.id=d.fid JOIN widths w ON w.fid=d.fid WHERE d.kind='lemma'",
        slots(inputs.len()), slots(support.len()), signature(query.is_some()),
    );
    let candidates = db.q(&sql, &args)?;
    let mut ranked = Vec::new();
    for r in candidates {
        let name = r[0].as_str();
        if inputs.contains(name) {
            continue;
        }
        let terms = words(name);
        let hits = terms.intersection(&vocabulary).count();
        let item = support.get(name);
        // A bare direct import is insufficient without lexical support.
        if hits == 0 && item.is_none() {
            continue;
        }
        let empty = Support::default();
        let item = item.unwrap_or(&empty);
        // An import not yet represented by any seed is a clue. A module
        // already represented gets the same modest bonus at every depth.
        let same = seed_modules.contains(r[3].as_str());
        let proximity = match r[4].as_str() {
            "1" if !same => {
                if missing == 1 {
                    2.75
                } else {
                    2.25
                }
            }
            "1" => 0.75,
            "0.5" => 0.5,
            _ => 0.0,
        };
        let score = item.score(
            r[6].parse().unwrap(),
            r[5].parse().unwrap(),
            hits,
            terms.len() - hits,
            best_vote,
        ) + proximity
            + if same { 0.5 } else { 0.0 }
            + query.as_ref().map_or(0.0, |q| q.score(&r[7]));
        ranked.push((
            score,
            item.weight,
            vec![
                r[0].clone(),
                r[1].clone(),
                r[2].clone(),
                item.evidence(&r[3]),
            ],
        ));
    }
    // Rank all signals together. Preserve the strongest independent
    // co-use suggestion in the first three without fixing every other slot.
    ranked.sort_unstable_by(|a, b| b.0.total_cmp(&a.0).then(a.2[0].cmp(&b.2[0])));
    if best_vote > 0.0 {
        if let Some(pos) = ranked.iter().position(|x| x.1 == best_vote) {
            if pos > 2 {
                ranked[2..=pos].rotate_right(1);
            }
        }
    }
    Ok(ranked.into_iter().take(n).map(|r| r.2).collect())
}

pub fn similar(db: &Db, name: &str, n: usize) -> Result<Rows> {
    // Upstream constants can be informative even when their definitions have
    // no local node in decl. Limit the expansion to 64 * 100 postings.
    db.q(
        "WITH rare AS (
            SELECT DISTINCT e.dst,f.df,t.name FROM node s
            CROSS JOIN edge e ON e.src=s.id CROSS JOIN freq f ON f.id=e.dst
            CROSS JOIN node t ON t.id=e.dst
            WHERE s.name=?1 AND f.df BETWEEN 2 AND 100 ORDER BY f.df,t.name LIMIT 64
        )
        SELECT v.name,p.path,d.line,'shared=' || min(r.name)
        FROM rare r CROSS JOIN edge e ON e.dst=r.dst
        CROSS JOIN decl d ON d.id=e.src AND d.fid=e.fid
        CROSS JOIN node v ON v.id=d.id CROSS JOIN file p ON p.id=d.fid
        WHERE v.name<>?1 AND d.kind IN ('lemma','def')
        GROUP BY d.id ORDER BY sum(1.0/(r.df+1)) DESC,v.name LIMIT ?2",
        &[name, &n.to_string()],
    )
}
