// Fast source-level hints only. Never execute user input or read the client's proof.
use crate::db::{Db, Result};
use std::collections::BTreeSet;

fn terms(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !c.is_alphanumeric())
        .filter(|s| s.chars().count() >= 3)
        .map(str::to_lowercase)
        .collect()
}

// The indexed signature can start with binders. A live goal usually has none.
// In a raw expression such as "∀ x : X, ..." the colon is not a header boundary.
fn conclusion(sig: &str) -> &str {
    let sig = sig.trim_start();
    if !sig.starts_with(['(', '[', '{', '⦃', ':']) {
        return sig;
    }
    let mut depth = 0i32;
    for (i, c) in sig.char_indices() {
        match c {
            '(' | '[' | '{' | '⦃' => depth += 1,
            ')' | ']' | '}' | '⦄' => depth -= 1,
            ':' if depth == 0 => return &sig[i + 1..],
            _ => (),
        }
    }
    sig
}

pub struct Goal {
    known: BTreeSet<String>,
    wanted: BTreeSet<String>,
    target: BTreeSet<String>,
    relations: BTreeSet<char>,
}

impl Goal {
    pub fn new(goal: &str, hypotheses: &str, seeds: &[Vec<String>]) -> Self {
        // ft.sig already contains split identifiers. Use the identical split
        // for the supplied goal, hypotheses and pasted Lean infoview state.
        let (locals, goal) = goal.rsplit_once('⊢').unwrap_or(("", goal));
        let mut known = terms(&crate::split(&format!("{locals}\n{hypotheses}")));
        for seed in seeds {
            known.extend(terms(&seed[2]));
        }
        let text = crate::split(goal);
        let tail = conclusion(&text);
        let mut wanted = terms(&text);
        wanted.retain(|t| !known.contains(t));
        Self {
            known,
            wanted,
            target: terms(tail),
            relations: tail
                .chars()
                .filter(|c| "=≤<≥>∃∀∈⊆↔≠∧∨∫∑".contains(*c))
                .collect(),
        }
    }

    pub fn score(&self, sig: &str) -> f64 {
        if sig.is_empty() {
            return 0.0;
        }
        let full = terms(sig);
        let common = full.intersection(&self.known).count();
        let new = full.intersection(&self.wanted).count();
        let tail = conclusion(sig);
        let target = terms(tail);
        let similarity = target.intersection(&self.target).count() as f64
            / (((1 + target.len()) * (1 + self.target.len())) as f64).sqrt();
        let relation = tail.chars().any(|c| self.relations.contains(&c));
        // Reward target symbols missing from the inputs more than repeated vocabulary.
        (new as f64).ln_1p() + 0.25 * (common as f64).ln_1p()
            - 0.5 * ((full.len() - common) as f64).ln_1p()
            + 0.5 * similarity
            + if relation { 0.25 } else { 0.0 }
    }
}

// When no seeds were supplied, use exact names and unambiguous indexed
// source identifiers. Never search proof text or guess by suffix frequency.
pub fn infer(db: &Db, goal: &str, hypotheses: &str) -> Result<Vec<String>> {
    let (locals, target) = goal.rsplit_once('⊢').unwrap_or(("", goal));
    let mut seen = BTreeSet::new();
    let args: Vec<_> = [target, locals, hypotheses]
        .into_iter()
        .flat_map(|s| s.split(|c: char| !c.is_alphanumeric() && !matches!(c, '.' | '_' | '\'')))
        .map(|s| s.trim_matches('.'))
        .filter(|s| s.chars().count() >= 3 && s.chars().any(char::is_alphabetic) && seen.insert(*s))
        .take(128)
        .collect();
    if args.is_empty() {
        return Ok(Vec::new());
    }
    let tokens: Vec<_> = (0..args.len()).map(|i| format!("({i},?)")).collect();
    let rows = db.q(
        &format!(
            "WITH tokens(pos,t) AS (VALUES {}),
        matches(pos,id) AS (
          SELECT pos,n.id FROM tokens JOIN node n ON n.name=t
          UNION SELECT pos,d.id FROM tokens CROSS JOIN hit h ON h.ident=t
          JOIN decl d ON d.fid=h.id>>32 AND d.line=(h.id&4294967295))
        SELECT n.name FROM matches m JOIN decl d ON m.id=d.id JOIN node n ON n.id=d.id
        WHERE d.fid IN allowed AND d.kind IN ('lemma','def')
        GROUP BY m.pos HAVING count(*)=1 ORDER BY m.pos LIMIT 32",
            tokens.join(",")
        ),
        &args,
    )?;
    Ok(rows.into_iter().flatten().collect())
}

#[test]
fn separates_binders_and_target() {
    assert_eq!(conclusion("(x : α) [h : X] : P x"), " P x");
    assert_eq!(conclusion("∀ x : α, P x"), "∀ x : α, P x");
    let g = Goal::new("h : IsClosed s\n⊢ IsCompact s", "", &[]);
    assert!(g.score("(h : Is Closed s) : Is Compact s") > g.score("(h : Is Closed s) : Is Open s"));
}
