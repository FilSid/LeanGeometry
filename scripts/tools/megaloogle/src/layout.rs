// Only inspect the first directory level when looking up a module. Full walks
// of library trees are reserved for an explicit index build.
use crate::{db::Result, module_name};
use std::{collections::BTreeSet, fs, io, path::Path};

const CONFIG: &str = "megaloogle.roots";
const MATHLIB: &str = ".lake/packages/mathlib";

pub fn optional(path: &str) -> Result<Option<String>> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{path}: {e}")),
    }
}

pub fn config() -> Result<String> {
    Ok(optional(CONFIG)?.unwrap_or_default())
}

// A root is a source directory prefix ("" or "src/") and one top-level module.
// Dependencies use the package directory as their source directory.
type Roots = BTreeSet<(String, String)>;

fn configured(text: &str, scope: &str) -> Result<Roots> {
    let mut roots = Roots::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields = line.split_whitespace().collect::<Vec<_>>();
        let invalid = || format!("{CONFIG}:{}: expected branch|upstream DIR MODULE", i + 1);
        let &[kind @ ("branch" | "upstream"), dir, lib] = fields.as_slice() else {
            return Err(invalid());
        };
        if !module_name(lib)
            || lib.contains('.')
            || (dir != "." && dir.split('/').any(|p| matches!(p, "" | "." | "..")))
        {
            return Err(invalid());
        }
        if kind == scope {
            let prefix = if dir == "." {
                String::new()
            } else {
                format!("{dir}/")
            };
            roots.insert((prefix, lib.to_owned()));
        }
    }
    Ok(roots)
}

fn discover(prefix: &str, roots: &mut Roots) -> Result<()> {
    let dir = if prefix.is_empty() { "." } else { prefix };
    for entry in fs::read_dir(dir).map_err(|e| format!("{dir}: {e}"))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let ty = entry.file_type().map_err(|e| e.to_string())?;
        let Ok(name) = entry.file_name().into_string() else {
            continue;
        };
        let lib = if ty.is_file() {
            let Some(stem) = name.strip_suffix(".lean") else {
                continue;
            };
            stem
        } else if ty.is_dir() {
            if prefix.is_empty() && matches!(name.as_str(), "test" | "tests") {
                if !entry.path().join("lakefile.lean").is_file()
                    && !entry.path().join("lakefile.toml").is_file()
                {
                    discover(&format!("{name}/"), roots)?;
                }
                continue;
            }
            // A library with no umbrella file usually has an uppercase name.
            // Lowercase names can also be inferred from built modules.
            if !name.starts_with(char::is_uppercase)
                && !Path::new(".lake/build/lib/lean").join(&name).is_dir()
            {
                continue;
            }
            &name
        } else {
            continue;
        };
        if module_name(lib)
            && !lib.contains('.')
            && lib != "lakefile"
            && !lib.eq_ignore_ascii_case("scratch")
        {
            roots.insert((prefix.to_owned(), lib.to_owned()));
        }
    }
    Ok(())
}

pub fn roots(scope: &str) -> Result<Roots> {
    let mut roots = configured(&config()?, scope)?;
    if roots.is_empty() {
        if scope == "branch" {
            discover("", &mut roots)?;
        } else if Path::new(MATHLIB).join("Mathlib").is_dir()
            || Path::new(MATHLIB).join("Mathlib.lean").is_file()
        {
            roots.insert((format!("{MATHLIB}/"), "Mathlib".to_owned()));
        }
    }
    Ok(roots)
}

pub fn has_upstream() -> Result<bool> {
    Ok(!roots("upstream")?.is_empty())
}

pub fn client_path(module: &str) -> Result<String> {
    if !module_name(module) {
        return Err("invalid client module".into());
    }
    let name = module.split('.').next().unwrap();
    let mut source = None;
    for (prefix, lib) in roots("branch")? {
        if lib == name {
            let path = format!("{prefix}{}.lean", module.replace('.', "/"));
            if !Path::new(&path).is_file() {
                continue;
            }
            if source.is_some() {
                return Err(format!("ambiguous sources for {module}"));
            }
            source = Some(path);
        }
    }
    source.ok_or_else(|| format!("no source for {module} in the branch roots"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn separate_scopes() {
        let roots = "# demo\nbranch . Foo\nbranch src Bar\nupstream vendor/lib Baz";
        assert_eq!(
            configured(roots, "branch").unwrap(),
            Roots::from([("".into(), "Foo".into()), ("src/".into(), "Bar".into())])
        );
        assert_eq!(
            configured(roots, "upstream").unwrap(),
            Roots::from([("vendor/lib/".into(), "Baz".into())])
        );
    }

    #[test]
    fn malformed_roots() {
        for line in [
            "branch /tmp Foo",
            "branch src/../a Foo",
            "branch . ../Foo",
            "branch . Foo.Bar",
            "branch Foo",
            "other src Foo",
        ] {
            assert!(configured(line, "branch").is_err(), "{line}");
        }
    }
}
