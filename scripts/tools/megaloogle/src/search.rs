use crate::{
    db::{Db, Result, Rows},
    index, layout, source, split,
};

fn terms(q: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    for word in split(q)
        .to_lowercase()
        .split(|c: char| !c.is_alphanumeric())
    {
        const STOP:&str="the any and for all has with that are from into this under have when only there such of in is on to at by";
        if word.len() < 2 || STOP.split_ascii_whitespace().any(|s| s == word) {
            continue;
        }
        // Common Lean abbreviations and word forms missed by English stemming.
        let alt = match word {
            "nonnegative" => "nonneg",
            "nonpositive" => "nonpos",
            "positive" => "pos",
            "negative" => "neg",
            "exponential" => "exp",
            "logarithm" => "log",
            "derivative" => "deriv",
            "convergence" | "limit" => "tendsto",
            "shrinking" => "shrinker",
            "equivalence" => "iff",
            "injective" => "inj",
            "surjective" => "surj",
            "identity" => "id",
            "inverse" => "inv",
            "equality" => "eq",
            "inequality" => "le",
            "bounded" => "bdd",
            _ => "",
        };
        let term = if alt.is_empty() {
            format!("\"{word}\"")
        } else {
            format!("(\"{word}\" OR \"{alt}\")")
        };
        if !tokens.contains(&term) {
            tokens.push(term);
        }
        if tokens.len() == 12 {
            break;
        }
    }
    tokens
}
pub fn find(db: &Db, query: &str, kind: Option<&str>, n: usize, upstream: bool) -> Result<Rows> {
    let filter = match kind {
        Some(k @ ("def" | "lemma" | "module" | "private")) => format!("h.kind='{k}'"),
        Some(_) => return Err("unknown declaration kind".into()),
        None => "h.kind IN ('def','lemma')".into(),
    };
    // An exact name must survive even when its BM25 score is outside
    // the shortlist. Resolve public names against the elaborated index.
    let mut out = Rows::new();
    if !query.contains(char::is_whitespace) {
        out = db.q(
            &format!(
                "SELECT v.name,f.path,d.line,d.kind FROM node v
          JOIN decl d ON d.id=v.id JOIN file f ON f.id=d.fid
          JOIN hit h ON h.id=((d.fid<<32)+d.line) WHERE v.name=? AND {filter}"
            ),
            &[query],
        )?;
        if out.len() == n {
            return Ok(out);
        }
    }
    let words = terms(query);
    if words.is_empty() {
        if !out.is_empty() {
            return Ok(out);
        }
        return Err("supply mathematical keywords or a Lean name".into());
    }
    // Require a rare term on large collections. Hundreds of thousands of
    // documents can contain a common word like "set" or "real".
    let mut queries = Vec::new();
    if upstream && words.len() > 1 {
        let mut sizes = Vec::new();
        for w in &words {
            let count = db.q("SELECT count(*) FROM ft WHERE ft MATCH ?", &[w])?[0][0]
                .parse::<usize>()
                .unwrap();
            if count > 0 {
                sizes.push((count, w.clone()));
            }
        }
        sizes.sort();
        if sizes.len() > 1 {
            let others = sizes[1..]
                .iter()
                .map(|x| x.1.as_str())
                .collect::<Vec<_>>()
                .join(" OR ");
            queries.push(format!("{} AND ({others})", sizes[0].1));
        }
    } else if words.len() > 1 {
        queries.push(words.join(" AND "));
    }
    queries.push(words.join(" OR "));
    // Rerank a fixed shortlist (the CLI maximum) so changing -n preserves
    // the prefix. Prefer an exact identifier, then let frequent use break
    // near ties. FTS5 scores are negative. Cap the bonus at 20% so common
    // declarations cannot overwhelm strong matches without reference data.
    let sql = format!(
        "WITH best AS MATERIALIZED (
        SELECT ft.rowid AS id,rank FROM ft CROSS JOIN hit h ON h.id=ft.rowid
        WHERE ft MATCH ? AND rank MATCH 'bm25(8.0,2.0,1.0)' AND {filter}
        ORDER BY rank LIMIT 100)
        SELECT coalesce(v.name,h.ident),p.path,max(h.id&4294967295,1),
          h.kind||CASE WHEN v.name IS NULL THEN ' source' ELSE '' END
        FROM best b JOIN hit h ON h.id=b.id JOIN file p ON p.id=h.id>>32
        LEFT JOIN decl d ON d.fid=p.id AND d.line=(h.id&4294967295)
        LEFT JOIN node v ON v.id=d.id LEFT JOIN freq u ON u.id=d.id
        ORDER BY (h.ident=?2 OR coalesce(v.name,'')=?2) DESC,
          b.rank * (1 + coalesce(0.2 * u.df / (u.df + 4),0)),h.id LIMIT ?3"
    );
    for expr in queries {
        for row in db.q(&sql, &[&expr, query, &n.to_string()])? {
            if !out.iter().any(|r| r[1..3] == row[1..3]) {
                out.push(row);
            }
            if out.len() == n {
                return Ok(out);
            }
        }
    }
    Ok(out)
}

pub fn show(db: &Db, name: &str, n: usize) -> Result<Rows> {
    let mut rows = db.q(
        "SELECT v.name,f.path,d.line,d.kind FROM node v
        JOIN decl d ON d.id=v.id JOIN file f ON f.id=d.fid WHERE v.name=?",
        &[name],
    )?;
    if rows.is_empty() {
        rows=db.q("SELECT h.ident,f.path,h.id&4294967295,h.kind||' source' FROM hit h
            JOIN file f ON f.id=(h.id>>32) WHERE h.ident=? AND h.kind!='module' ORDER BY h.id LIMIT ?",&[name,&n.to_string()])?;
    }
    Ok(rows)
}

// Keep one TSV row per result, including for multi-byte Lean notation.
fn excerpt(text: &str, line: &str) -> String {
    let Some(i) = line.parse::<usize>().ok().and_then(|n| n.checked_sub(1)) else {
        return String::new();
    };
    let text = text
        .lines()
        .nth(i)
        .unwrap_or_default()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if text.chars().count() <= 240 {
        text
    } else {
        format!("{}…", text.chars().take(239).collect::<String>())
    }
}

fn branch_ilean(module: &str) -> String {
    format!(".lake/build/lib/lean/{}.ilean", module.replace('.', "/"))
}

fn client_paths(m: &str) -> Result<(String, String)> {
    Ok((layout::client_path(m)?, branch_ilean(m)))
}

fn client_stamps(src: &str, il: &str, origin: Option<&str>) -> Result<(String, String)> {
    let (mut since, source) = index::fingerprint(src)?;
    if let Some(module) = origin {
        since = since.max(index::fingerprint(&branch_ilean(module))?.0);
    }
    let (built, refs) = index::fingerprint(il)?;
    if built < since {
        return Err(format!("stale client references for {src}"));
    }
    Ok((source, refs))
}

// Only a resolved local module name enters the import. Pass the declaration
// and test as data. Recheck both sides after Lean has loaded the interface.
pub fn interface(db: &Db, r: &[String], client: Option<&str>) -> Result<String> {
    let stored = db.q("SELECT stamp,mod,refs FROM file WHERE path=?", &[&r[1]])?;
    let module = &stored[0][1];
    if !crate::module_name(module) {
        return Err("expected a local library module".into());
    }
    let il = branch_ilean(module);
    let ol = il.replace(".ilean", ".olean");
    let paths = client.map(client_paths).transpose()?;
    let snapshot = || -> Result<_> {
        let (source_time, src) = index::fingerprint(&r[1])?;
        let (built, object) = index::fingerprint(&ol)?;
        let (ref_time, refs) = index::fingerprint(&il)?;
        if src != stored[0][0] || refs != stored[0][2] || !(source_time..=ref_time).contains(&built)
        {
            return Err(format!(
                "STALE {module} (check build and refresh branch index)"
            ));
        }
        let test = paths
            .as_ref()
            .map(|(s, i)| client_stamps(s, i, Some(module)))
            .transpose()?;
        Ok((object, test))
    };
    let before = snapshot()?;
    let script = format!(
        "module\nimport {module}\n{}",
        include_str!("Interface.lean")
    );
    let text = crate::lean(
        &script,
        &[
            ("LG_MODULE", module),
            ("LG_NAME", &r[0]),
            ("LG_CLIENT", client.unwrap_or("")),
            (
                "LG_CLIENT_FILE",
                paths.as_ref().map_or("", |(src, _)| src.as_str()),
            ),
        ],
    )?;
    if snapshot()? != before {
        return Err("interface or example changed during lookup".into());
    }
    if !text.starts_with(&r[0]) || text.contains('⋯') {
        return Err("incomplete Lean output, inspect the type and caller directly".into());
    }
    Ok(format!("import {module}\n{}", text.trim_end()))
}

// The index narrows the candidate files. Resolve actual example references from
// current client .ileans, including an explicitly requested, not-yet-indexed test.
pub fn examples(
    db: &Db,
    name: &str,
    at: Option<&str>,
    n: usize,
    origin: Option<&str>,
) -> Result<Rows> {
    let modules = if let Some(m) = at {
        vec![vec![m.to_owned(), layout::client_path(m)?]]
    } else {
        db.q(
            "SELECT DISTINCT f.mod,f.path FROM node v JOIN edge e ON e.dst=v.id
              JOIN node caller ON caller.id=e.src JOIN file f ON f.id=e.fid
              WHERE v.name=? AND caller.name GLOB '*._example' ORDER BY f.mod",
            &[name],
        )?
    };
    let mut out = vec![];
    for module in modules {
        let m = &module[0];
        let src = &module[1];
        let il = branch_ilean(m);
        let stamps = || client_stamps(src, &il, origin);
        let before = match stamps() {
            Ok(pair) => pair,
            Err(e) if at.is_some() => return Err(e),
            Err(e) => {
                eprintln!("{e}");
                continue;
            }
        };
        let data = index::read(&il)?;
        let text = index::read(src)?;
        if stamps()? != before {
            return Err(format!("{m} changed during lookup"));
        }
        if db
            .q("SELECT 1 WHERE json_extract(?,'$.module')=?", &[&data, m])?
            .is_empty()
        {
            return Err(format!("wrong .ilean module for {m}"));
        }
        let rows = db.q(
            "SELECT DISTINCT (u.value->>0)+1, r.key->>'$.c.m'
             FROM json_each(?1,'$.references') r, json_each(r.value,'$.usages') u
             WHERE json_valid(r.key) AND r.key->>'$.c.n'=?2 AND r.key->>'$.c.m' IS NOT NULL
             AND (?4='' OR r.key->>'$.c.m'=?4)
             AND (u.value->>4) GLOB '*._example' ORDER BY 1,2 LIMIT ?3",
            &[
                &data,
                name,
                &(n - out.len()).to_string(),
                origin.unwrap_or(""),
            ],
        )?;
        for row in rows {
            let site = excerpt(&text, &row[0]);
            if !site.is_empty() {
                out.push(vec![
                    name.to_owned(),
                    src.clone(),
                    row[0].clone(),
                    if origin.is_some() {
                        site
                    } else {
                        format!("example | import {} | {site}", row[1])
                    },
                ]);
            }
        }
        if out.len() == n {
            break;
        }
    }
    Ok(out)
}

// Resolve a small source slice in the caller's own snapshot. A witness from
// a restricted search must point at that witness, never at an arbitrary client.
pub fn context(db: &Db, r: &mut [String], usage: bool, client: Option<&str>) -> Result<()> {
    let line = r[2].parse::<usize>().map_err(|_| "invalid line")?;
    let text = index::read(&r[1])?;
    let stored = db.q("SELECT stamp,mod,refs FROM file WHERE path=?", &[&r[1]])?;
    if index::stamp(&r[1])? != stored[0][0] {
        return Err(format!("{} changed during lookup", r[1]));
    }
    // Keep context inside the same evidence boundary as the recommendation.
    // A shared seed occurs in the candidate itself. An import alone carries
    // no call site. Never substitute a later caller for either.
    let evidence = r[3].clone();
    let (target, witness) = if let Some(seed) = evidence.strip_prefix("shared=") {
        (seed, r[0].as_str())
    } else {
        (
            r[0].as_str(),
            evidence
                .strip_prefix("via=")
                .or_else(|| evidence.strip_prefix("used_by="))
                .unwrap_or(""),
        )
    };
    let (target, witness) = (target.to_owned(), witness.to_owned());
    let resolved = !r[3].ends_with(" source") && !r[3].starts_with("private");
    source::scan(&text, |l, _, _, _, sig| {
        if l == line {
            r[3].push(' ');
            r[3].push_str(&sig.split_whitespace().collect::<Vec<_>>().join(" "));
        }
    });
    if usage || client.is_some() {
        r[3].push_str(&format!(" | import {}", stored[0][1]));
    }
    if let Some(m) = client {
        let module = &stored[0][1];
        let il = branch_ilean(module);
        let sites = examples(db, &target, Some(m), 1, Some(module))?;
        if index::stamp(&il)? != stored[0][2] || index::stamp(&r[1])? != stored[0][0] {
            return Err(format!("STALE {module} (refresh branch index)"));
        }
        let v = sites
            .first()
            .ok_or_else(|| format!("no resolved example of {target} in {m}"))?;
        r[3].push_str(&format!(" | example {}:{} | {}", v[1], v[2], v[3]));
    } else if usage && resolved && !evidence.starts_with("import=") {
        let sites = db.q(
            "SELECT f.path,e.line,f.stamp FROM node n
          CROSS JOIN edge e ON e.dst=n.id CROSS JOIN file f ON f.id=e.fid
          WHERE n.name=?1 AND (?2='' OR EXISTS (
            SELECT 1 FROM node v JOIN decl d ON d.id=v.id
            WHERE v.name=?2 AND e.src=d.id AND e.fid=d.fid)) LIMIT 1",
            &[&target, &witness],
        )?;
        if let Some(v) = sites.first() {
            if let Ok(client) = index::read(&v[0]) {
                if index::stamp(&v[0]).as_ref() == Ok(&v[2]) {
                    r[3].push_str(&format!(
                        " | use {}:{} | {}",
                        v[0],
                        v[1],
                        excerpt(&client, &v[1])
                    ));
                }
            }
        }
    }
    Ok(())
}

pub fn refs(db: &Db, cmd: &str, name: &str, n: usize) -> Result<Rows> {
    let (a, b) = if cmd == "uses" {
        ("dst", "src")
    } else {
        ("src", "dst")
    };
    db.q(
        &format!(
            "SELECT t.name,p.path,e.line,'{cmd}' FROM node s
        CROSS JOIN edge e ON e.{a}=s.id CROSS JOIN node t ON t.id=e.{b}
        CROSS JOIN file p ON p.id=e.fid WHERE s.name=? ORDER BY p.path,e.line,t.name LIMIT ?"
        ),
        &[name, &n.to_string()],
    )
}
