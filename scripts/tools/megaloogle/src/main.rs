// Run from the worktree root. See docs/premise-search.md.
mod db;
mod goal;
mod graph;
mod index;
mod layout;
mod search;
mod source;
use db::{Db, Result, Rows};
use std::{
    env, fs,
    io::{self, Write},
    path::Path,
    process::{Command, Stdio},
};

const USAGE: &str = "megaloogle build [--scope branch|upstream|both]
megaloogle find WORDS [--kind def|lemma|module|private] [--scope ...] [-n 4]
megaloogle show NAME | uses NAME | deps NAME | similar NAME [--scope ...] [-n 4]
megaloogle show NAME --at CLIENT (branch excerpt and one resolved example)
megaloogle show NAME --full [--at CLIENT] (branch type and optional example RHS via Lean)
megaloogle uses NAME --examples [--at CLIENT] [-n 2]
megaloogle suggest [SEED ...] [--at MODULE] [--goal TYPE] [--hyp TYPE ...] [-n 4]
Omit seeds only with --at and --goal. Repeat --hyp for additional hypotheses.
megaloogle match MODULE 'CONCLUSION' NAME ...
Add --context to find/show/suggest/similar for imports, signatures and a use site.
Add --match MODULE 'CONCLUSION' to find for Lean filtering (trusted input).";

fn split(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev = ' ';
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_ascii_uppercase()
            && (prev.is_ascii_lowercase()
                || prev.is_ascii_digit()
                || prev.is_ascii_uppercase()
                    && chars.peek().is_some_and(|x| x.is_ascii_lowercase()))
        {
            out.push(' ');
        }
        out.push(c);
        prev = c;
    }
    out
}

fn option(args: &mut Vec<String>, key: &str) -> Result<Option<String>> {
    if let Some(pos) = args.iter().position(|x| x == key) {
        if pos + 1 == args.len() || args[pos + 1].starts_with("--") {
            return Err(format!("missing value for {key}"));
        }
        args.remove(pos);
        return Ok(Some(args.remove(pos)));
    }
    Ok(None)
}

fn lean(script: &str, vars: &[(&str, &str)]) -> Result<String> {
    let mut cmd = if let Some(path) =
        env::var_os("MEGALOOGLE_LEAN").or_else(|| env::var_os("LEAN_GEOMETRY_LEAN"))
    {
        Command::new(path)
    } else {
        let mut lake = Command::new("lake");
        lake.args(["env", "lean"]);
        lake
    };
    let mut p = cmd
        .arg("--stdin")
        .env_remove("LG_MODULE")
        .envs(vars.iter().copied())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    p.stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .map_err(|e| e.to_string())?;
    let output = p.wait_with_output().map_err(|e| e.to_string())?;
    let text = String::from_utf8(output.stdout).map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(format!("Lean failed\n{text}"));
    }
    Ok(text)
}

fn module_name(m: &str) -> bool {
    m.split('.').all(|s| {
        !s.is_empty()
            && s.chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
    })
}

fn check(args: &[String]) -> Result<Vec<String>> {
    if args.len() < 3 || args.iter().any(|x| x.contains(['\n', '\r'])) || !module_name(&args[0]) {
        return Err(USAGE.into());
    }
    let script = format!(
        "import {}\n{}\n#premise {}\n",
        args[0],
        include_str!("Match.lean"),
        args[1]
    );
    Ok(lean(&script, &[("LG_CANDIDATES", &args[2..].join("\n"))])?
        .lines()
        .filter(|s| args[2..].iter().any(|x| x == s))
        .map(String::from)
        .collect())
}

fn run() -> Result<()> {
    let mut args = env::args().skip(1).collect::<Vec<_>>();
    if args.is_empty() || args[0] == "--help" {
        println!("{USAGE}");
        return Ok(());
    }
    let cmd = args.remove(0);
    if cmd == "--version" {
        // Probe the linked system library. Python may use another SQLite build.
        let db = Db::open(":memory:", true)?;
        let version = &db.q("SELECT sqlite_version()", &[])?[0][0];
        db.exec("SELECT value->>0 FROM json_each('[[1]]');
                 CREATE VIRTUAL TABLE ft USING fts5(name,tokenize='porter unicode61 remove_diacritics 2')")
            .map_err(|e| format!("SQLite {version}: need SQLite 3.38+ with JSON and FTS5: {e}"))?;
        println!(
            "megaloogle {} (SQLite {version})",
            env!("CARGO_PKG_VERSION")
        );
        return Ok(());
    }
    if cmd == "match" {
        for name in check(&args)? {
            println!("{name}");
        }
        return Ok(());
    }
    let goal = option(&mut args, "--goal")?;
    let mut hypotheses = Vec::new();
    while let Some(h) = option(&mut args, "--hyp")? {
        hypotheses.push(h);
    }
    if (goal.is_some() && cmd != "suggest")
        || (goal.is_none() && !hypotheses.is_empty())
        || goal.as_ref().is_some_and(|g| g.trim().is_empty())
    {
        return Err(USAGE.into());
    }
    let hypotheses = hypotheses.join("\n");
    let context = args.iter().any(|x| x == "--context");
    let full = args.iter().any(|x| x == "--full");
    args.retain(|x| x != "--full");
    if context && !matches!(cmd.as_str(), "find" | "show" | "similar" | "suggest") {
        return Err(USAGE.into());
    }
    args.retain(|x| x != "--context");
    let examples = args.iter().any(|x| x == "--examples");
    args.retain(|x| x != "--examples");
    let pattern = if let Some(i) = args.iter().position(|x| x == "--match") {
        if cmd != "find" || args.len() < i + 3 {
            return Err(USAGE.into());
        }
        args.remove(i);
        Some(vec![args.remove(i), args.remove(i)])
    } else {
        None
    };
    let n: usize = option(&mut args, "-n")?
        .unwrap_or_else(|| if context || examples { "2" } else { "4" }.into())
        .parse()
        .ok()
        .filter(|n| (1..=100).contains(n))
        .ok_or("use -n 1..100")?;
    let at = option(&mut args, "--at")?;
    let client = at.as_deref().filter(|_| cmd == "show");
    let kind = option(&mut args, "--kind")?;
    let scope = match option(&mut args, "--scope")? {
        Some(scope) => scope,
        None if matches!(cmd.as_str(), "build" | "find" | "show")
            && client.is_none()
            && !full
            && layout::has_upstream()? =>
        {
            "both".into()
        }
        None => "branch".into(),
    };
    let scopes = match scope.as_str() {
        "branch" => vec!["branch"],
        "upstream" => vec!["upstream"],
        "both" => vec!["branch", "upstream"],
        _ => return Err(USAGE.into()),
    };
    if args.iter().any(|x| x.starts_with('-'))
        || (examples && (cmd != "uses" || scope != "branch"))
        || (at.is_some() && cmd != "suggest" && !examples && client.is_none())
        || ((client.is_some() || full) && scope != "branch")
        || (full && (cmd != "show" || context))
        || (kind.is_some() && cmd != "find")
        || !match cmd.as_str() {
            "build" => args.is_empty(),
            "find" => !args.is_empty(),
            "suggest" => !args.is_empty() || (at.is_some() && goal.is_some()),
            "show" | "similar" | "uses" | "deps" => args.len() == 1,
            _ => false,
        }
    {
        return Err(USAGE.into());
    }
    let dir = env::var("MEGALOOGLE_DIR").unwrap_or_else(|_| ".lake/megaloogle".into());
    if !Path::new("lean-toolchain").is_file() {
        return Err("run from a Lean project root containing lean-toolchain".into());
    }
    if cmd == "build" {
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    }
    let mut answers = vec![];
    for scope in scopes {
        let db = Db::open(&format!("{dir}/{scope}.db"), cmd == "build")
            .map_err(|e| format!("{e} (run megaloogle build --scope {scope})"))?;
        if cmd == "build" {
            index::build(&db, scope)?;
            continue;
        }
        db.exec("BEGIN")?;
        if db
            .q("SELECT 1 FROM meta WHERE pins=?", &[&index::pins()?])?
            .is_empty()
        {
            return Err(format!("{scope} pins changed, run megaloogle build"));
        }
        let rows: Rows = match cmd.as_str() {
            "find" => search::find(
                &db,
                &args.join(" "),
                kind.as_deref(),
                if pattern.is_some() { n.max(32) } else { n },
                scope == "upstream",
            )?,
            "show" => search::show(&db, &args[0], n)?,
            "uses" if examples => search::examples(&db, &args[0], at.as_deref(), n, None)?,
            "uses" | "deps" => search::refs(&db, &cmd, &args[0], n)?,
            "similar" => graph::similar(&db, &args[0], n)?,
            "suggest" => {
                graph::suggest(&db, &args, at.as_deref(), goal.as_deref(), &hypotheses, n)?
            }
            _ => unreachable!(),
        };
        if (client.is_some() || full) && (rows.len() != 1 || rows[0][3].ends_with(" source")) {
            return Err("expected one resolved branch declaration by full name".into());
        }
        for (rank, mut r) in rows.into_iter().enumerate() {
            let stamp = db.q("SELECT stamp FROM file WHERE path=?", &[&r[1]])?;
            let stale =
                !examples && index::stamp(&r[1]).ok().as_ref() != stamp.first().map(|v| &v[0]);
            if pattern.is_some() && (stale || r[3].ends_with(" source")) {
                continue;
            }
            if stale && (client.is_some() || full) {
                return Err(format!("STALE {} (refresh branch index)", r[1]));
            }
            if full {
                r[3] = search::interface(&db, &r, client)?;
            } else if !stale && (context || cmd == "show") {
                search::context(&db, &mut r, context, client)?;
            }
            answers.push((
                rank,
                r[0].clone(),
                format!(
                    "{}\t{}:{}\t{}{}",
                    r[0],
                    r[1],
                    r[2],
                    if stale { "STALE " } else { "" },
                    r[3]
                ),
            ));
        }
    }
    answers.sort_by_key(|r| (cmd == "find" && args.len() == 1 && r.1 != args[0], r.0));
    if let Some(mut inputs) = pattern {
        if answers.is_empty() {
            return Ok(());
        }
        inputs.extend(answers.iter().map(|r| r.1.clone()));
        let hits = check(&inputs)?;
        answers.retain(|row| hits.contains(&row.1));
    }
    let mut stdout = io::stdout().lock();
    for (_, _, row) in answers.iter().take(n) {
        writeln!(stdout, "{row}").map_err(|e| e.to_string())?;
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
