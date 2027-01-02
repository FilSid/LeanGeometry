use crate::{
    db::{Db, Result},
    layout, source, split,
};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::Path,
    time::{Instant, UNIX_EPOCH},
};

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS meta(pins TEXT);
CREATE TABLE IF NOT EXISTS file(id INTEGER PRIMARY KEY, path TEXT UNIQUE, mod TEXT, stamp TEXT, refs TEXT);
CREATE INDEX IF NOT EXISTS module ON file(mod);
CREATE TABLE IF NOT EXISTS hit(id INTEGER PRIMARY KEY, ident TEXT, kind TEXT);
CREATE INDEX IF NOT EXISTS identifier ON hit(ident);
CREATE TABLE IF NOT EXISTS node(id INTEGER PRIMARY KEY, name TEXT UNIQUE);
CREATE TABLE IF NOT EXISTS decl(id INTEGER PRIMARY KEY, fid INTEGER, line INTEGER, kind TEXT);
CREATE INDEX IF NOT EXISTS loc ON decl(fid,line);
CREATE TABLE IF NOT EXISTS edge(src INTEGER,dst INTEGER,fid INTEGER,line INTEGER,PRIMARY KEY(dst,src,fid)) WITHOUT ROWID;
CREATE INDEX IF NOT EXISTS caller ON edge(src);
CREATE INDEX IF NOT EXISTS byfile ON edge(fid);
CREATE TABLE IF NOT EXISTS freq(id INTEGER PRIMARY KEY,df INTEGER);
CREATE TEMP TABLE raw(src TEXT,dst TEXT,line INTEGER);
CREATE TEMP TABLE touched(id INTEGER PRIMARY KEY)";

pub fn read(path: &str) -> Result<String> {
    fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}
pub fn pins() -> Result<String> {
    Ok(format!(
        "v5\n{:?}\n{:?}\n{:?}",
        read("lean-toolchain")?,
        layout::optional("lake-manifest.json")?,
        layout::config()?
    ))
}
pub fn stamp(p: &str) -> Result<String> {
    fingerprint(p).map(|(_, value)| value)
}
pub fn fingerprint(p: &str) -> Result<(u128, String)> {
    let m = fs::metadata(p).map_err(|e| format!("{p}: {e}"))?;
    let t = m
        .modified()
        .map_err(|e| e.to_string())?
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?;
    Ok((t.as_nanos(), format!("{}:{}", t.as_nanos(), m.len())))
}
fn walk(dir: &Path, paths: &mut Vec<String>) -> Result<()> {
    if dir.join("lakefile.lean").is_file() || dir.join("lakefile.toml").is_file() {
        return Ok(());
    }
    for e in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let e = e.map_err(|e| e.to_string())?;
        if e.file_name().as_encoded_bytes().starts_with(b".") {
            continue;
        }
        let ty = e.file_type().map_err(|e| e.to_string())?;
        if ty.is_dir() {
            walk(&e.path(), paths)?;
        } else if ty.is_file() && e.path().extension().is_some_and(|x| x == "lean") {
            paths.push(e.path().display().to_string());
        }
    }
    Ok(())
}

fn inputs(scope: &str) -> Result<Vec<(String, String, String)>> {
    let mut all = Vec::new();
    let mut modules = HashSet::new();
    for (src, lib) in layout::roots(scope)? {
        let pkg = if scope == "branch" { "" } else { &src };
        let mut files = vec![];
        let base = format!("{src}{lib}");
        let dir = Path::new(&base);
        if dir.is_dir() && !dir.is_symlink() {
            walk(dir, &mut files)?;
        }
        let umbrella = format!("{base}.lean");
        if Path::new(&umbrella).is_file() && !Path::new(&umbrella).is_symlink() {
            files.push(umbrella);
        }
        if files.is_empty() && !dir.is_dir() {
            return Err(format!("no library at {base} (check megaloogle.roots)"));
        }
        for path in files {
            let m = &path[src.len()..path.len() - 5];
            let il = format!("{pkg}.lake/build/lib/lean/{m}.ilean");
            let module = m.replace('/', ".");
            if !modules.insert(module.clone()) {
                return Err(format!(
                    "multiple sources for {module} (check megaloogle.roots)"
                ));
            }
            all.push((path, module, il));
        }
    }
    if all.is_empty() {
        return Err(format!("no {scope} sources found (check megaloogle.roots)"));
    }
    all.sort_unstable();
    Ok(all)
}

fn references(db: &Db, fid: &str, data: &str) -> Result<()> {
    // Use SQLite JSON to decode Lean's .ilean format, including the JSON object keys.
    db.q(
        // A module can both re-export a dependency and import all of it.
        // Merge those permissions independently, regardless of source order.
        "INSERT INTO imp
          SELECT ?1,value->>0,min(coalesce(value->>1,0)),max(coalesce(value->>2,0))
          FROM json_each(?2,'$.directImports') GROUP BY value->>0",
        &[fid, data],
    )?;
    db.q("INSERT OR IGNORE INTO node(name) SELECT key FROM json_each(?,'$.decls') WHERE substr(key,1,1)!='_'",&[data])?;
    db.q(
        "INSERT OR REPLACE INTO decl
        SELECT n.id,?1,(d.value->>4)+1,coalesce(h.kind,'other')
        FROM json_each(?2,'$.decls') d JOIN node n ON n.name=d.key
        LEFT JOIN hit h ON h.id=((?1<<32)+(d.value->>4)+1)
        WHERE substr(d.key,1,1)!='_'",
        &[fid, data],
    )?;
    db.q(
        "INSERT INTO raw
        SELECT u.value->>4,r.key->>'$.c.n',(u.value->>0)+1
        FROM json_each(?,'$.references') r, json_each(r.value,'$.usages') u
        WHERE json_valid(r.key) AND (r.key->>'$.c.n') IS NOT NULL
        AND substr(r.key->>'$.c.n',1,1)!='_'
        AND (r.key->>'$.c.m') NOT GLOB 'Init.*' AND (r.key->>'$.c.m') NOT GLOB 'Std.*'
        AND (r.key->>'$.c.m') NOT GLOB 'Lean.*' AND (u.value->>4)!=(r.key->>'$.c.n')",
        &[data],
    )?;
    db.exec("INSERT OR IGNORE INTO node(name) SELECT src FROM raw UNION SELECT dst FROM raw")?;
    db.q(
        "INSERT INTO edge SELECT s.id,t.id,?1,min(r.line) FROM raw r
        JOIN node s ON s.name=r.src JOIN node t ON t.name=r.dst GROUP BY s.id,t.id",
        &[fid],
    )?;
    db.exec("DELETE FROM raw")
}

fn touched(db: &Db, fid: &str) -> Result<()> {
    db.q(
        "INSERT OR IGNORE INTO touched SELECT dst FROM edge WHERE fid=?",
        &[fid],
    )?;
    Ok(())
}

fn remove(db: &Db, fid: &str) -> Result<()> {
    touched(db, fid)?;
    for table in ["ft", "hit"] {
        db.q(
            &format!("DELETE FROM {table} WHERE rowid BETWEEN (?1<<32) AND ((?1<<32)+4294967295)"),
            &[fid],
        )?;
    }
    for table in ["imp", "decl", "edge"] {
        db.q(&format!("DELETE FROM {table} WHERE fid=?"), &[fid])?;
    }
    db.q("DELETE FROM file WHERE id=?", &[fid])?;
    Ok(())
}

pub fn build(db: &Db, scope: &str) -> Result<()> {
    let start = Instant::now();
    db.exec("PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL; PRAGMA cache_size=-32768; BEGIN IMMEDIATE")?;
    db.exec(SCHEMA)?;
    let pins = pins()?;
    let changed = db
        .q("SELECT 1 FROM meta WHERE pins=?", &[&pins])?
        .is_empty();
    if changed {
        // Reset corpus statistics as well as postings. With contentless_delete
        // the SQLite builds we tested retain deleted rows in BM25 totals.
        db.exec(
            "DROP TABLE IF EXISTS ft;
            CREATE VIRTUAL TABLE ft USING fts5(name,doc,sig,tokenize='porter unicode61 remove_diacritics 2');
            DELETE FROM file;
            DELETE FROM hit;
            DELETE FROM decl;
            DELETE FROM edge;
            DELETE FROM node;
            DROP TABLE IF EXISTS imp;
            CREATE TABLE imp(fid INTEGER,dst TEXT,private INTEGER,all_deps INTEGER,
                PRIMARY KEY(fid,dst)) WITHOUT ROWID",
        )?;
    }
    let mut old: HashMap<_, _> = db
        .q("SELECT path,id,stamp,refs FROM file", &[])?
        .into_iter()
        .map(|v| (v[0].clone(), v))
        .collect();
    let files = inputs(scope)?;
    let mut todo = vec![];
    let mut compiled = 0;
    for (path, m, il) in &files {
        let (modified, st) = fingerprint(path)?;
        let refs = fingerprint(il)
            .ok()
            .filter(|(t, _)| *t >= modified)
            .map(|(_, value)| value)
            .unwrap_or_default();
        if !refs.is_empty() {
            compiled += 1;
        }
        if let Some(v) = old.remove(path) {
            if st == v[2] && refs == v[3] {
                continue;
            }
            remove(db, &v[1])?;
        }
        todo.push((path, m, il, st, refs));
    }
    for v in old.values() {
        remove(db, &v[1])?;
    }
    if changed {
        db.exec("DELETE FROM meta")?;
        db.q("INSERT INTO meta VALUES(?)", &[&pins])?;
    }
    let mut hit = db.prepare("INSERT INTO hit VALUES(?,?,?)")?;
    let mut ft = db.prepare("INSERT INTO ft(rowid,name,doc,sig) VALUES(?,?,?,?)")?;
    for (path, m, il, st, refs) in &todo {
        let fid = &db.q(
            "INSERT INTO file(path,mod,stamp,refs) VALUES(?,?,?,?) RETURNING id",
            &[path, m, st, refs],
        )?[0][0];
        let base = fid.parse::<u64>().unwrap() << 32;
        let s = read(path)?;
        let mut insert =
            |line: usize, name: &str, kind: &str, doc: &str, sig: &str| -> Result<()> {
                let id = (base + line as u64).to_string();
                hit.q(&[&id, name, kind])?;
                ft.q(&[&id, &split(name), &split(doc), &split(sig)])?;
                Ok(())
            };
        // Test sources stay out of BM25. Their compiled uses still count
        // towards the reference bonus and provide example sites.
        if !path.starts_with("test/") && !path.starts_with("tests/") {
            insert(0, m, "module", "", "")?;
            let mut status = Ok(());
            source::scan(&s, |l, n, k, d, t| {
                if status.is_ok() {
                    status = insert(l, n, k, d, t)
                }
            });
            status.map_err(|e| format!("{path}: {e}"))?;
        }
        if !refs.is_empty() {
            let data = read(il)?;
            if db
                .q("SELECT 1 WHERE json_extract(?,'$.module')=?", &[&data, m])?
                .is_empty()
            {
                return Err(format!("expected {m} in {il} (check megaloogle.roots)"));
            }
            references(db, fid, &data).map_err(|e| format!("{il}: {e}"))?;
            if !changed {
                touched(db, fid)?;
            }
        }
        if st != &stamp(path)? || (!refs.is_empty() && refs != &stamp(il)?) {
            return Err(format!("{path} changed during indexing, retry"));
        }
    }
    if changed {
        db.exec("DELETE FROM freq; INSERT INTO freq SELECT dst,count(*) FROM edge GROUP BY dst")?;
    } else if !todo.is_empty() || !old.is_empty() {
        // Only postings from the old and new versions can have changed.
        db.exec(
            "DELETE FROM freq WHERE id IN touched;
            INSERT INTO freq SELECT dst,count(*) FROM edge WHERE dst IN touched GROUP BY dst",
        )?;
    }
    if pins != self::pins()? {
        return Err("project pins changed during indexing, retry".into());
    }
    db.exec("COMMIT")?;
    eprintln!(
        "{scope}: {} files, {compiled} reference files, {} indexed, {} deleted ({:.2?})",
        files.len(),
        todo.len(),
        old.len(),
        start.elapsed()
    );
    Ok(())
}
