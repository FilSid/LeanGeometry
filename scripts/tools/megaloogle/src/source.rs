// Read only declaration headers. The .ilean carries resolved names and references.
fn chunk(s: &str, n: usize) -> &str {
    &s[..s.floor_char_boundary(n.min(s.len()))]
}
pub fn scan(s: &str, mut emit: impl FnMut(usize, &str, &str, &str, &str)) {
    let (mut depth, mut doc, mut docstart, mut offset) = (0, "", 0, 0);
    let mut quoted = false;
    for (i, line) in s.split_inclusive('\n').enumerate() {
        let mut text = line.trim_start();
        let end = offset + line.len();
        if depth == 0 && !quoted && !text.starts_with("--") {
            while let Some(attrs) = text.strip_prefix("@[") {
                if let Some((_, suffix)) = attrs.split_once(']') {
                    text = suffix.trim_start();
                } else {
                    break;
                }
            }
            let mut private = false;
            let mut words = text.split_whitespace();
            while let Some(w) = words.next() {
                let kind = match w {
                    "private" => {
                        private = true;
                        continue;
                    }
                    "noncomputable" | "public" | "protected" | "unsafe" | "partial" | "local"
                    | "scoped" => continue,
                    "def" | "abbrev" | "structure" | "class" | "inductive" | "opaque" => "def",
                    "theorem" | "lemma" | "alias" | "axiom" => "lemma",
                    _ => break,
                };
                if let Some(tok) = words.next() {
                    let name = tok
                        .split(['(', ')', '{', '}', ':', '[', ']'])
                        .next()
                        .unwrap();
                    if !name.is_empty() && !name.starts_with("--") {
                        let start = name.as_ptr() as usize + name.len() - s.as_ptr() as usize;
                        let sig = chunk(&s[start..], 640);
                        let sig = sig
                            .split(":=")
                            .next()
                            .unwrap()
                            .split("\n\n")
                            .next()
                            .unwrap()
                            .split(" where")
                            .next()
                            .unwrap();
                        emit(
                            i + 1,
                            name,
                            if private { "private" } else { kind },
                            chunk(doc, 650),
                            sig,
                        );
                    }
                }
                doc = "";
                break;
            }
            if !text.is_empty() && !text.starts_with(['@', '/']) {
                doc = "";
            }
        }
        let chars = line.as_bytes();
        let mut j = 0;
        while j < chars.len() {
            if quoted {
                match chars[j] {
                    b'\\' => j += 2,
                    b'"' => {
                        quoted = false;
                        j += 1;
                    }
                    _ => j += 1,
                }
            } else if depth == 0 && chars[j] == b'"' {
                quoted = true;
                j += 1;
            } else if depth == 0 && chars[j..].starts_with(b"--") {
                break;
            } else if chars[j..].starts_with(b"/-") {
                if depth == 0 {
                    docstart = offset + j;
                }
                depth += 1;
                j += 2;
            } else if depth > 0 && chars[j..].starts_with(b"-/") {
                depth -= 1;
                if depth == 0 && s[docstart..].starts_with("/--") && offset + j >= docstart + 3 {
                    doc = &s[docstart + 3..offset + j];
                }
                j += 2;
            } else {
                j += 1;
            }
        }
        offset = end;
    }
}

#[test]
fn comments_and_signatures() {
    let text = r#"/- /- nested -/
theorem hidden : True := trivial
-/
def s := "
theorem not_a_decl : False"
 /-- A geometric fact. -/
@[simp] protected theorem A.α (x : ℕ) : x = x := rfl
private lemma onlyHere : True := trivial"#;
    let mut found = vec![];
    scan(text, |i, n, k, d, s| {
        found.push((
            i,
            n.to_owned(),
            k.to_owned(),
            d.trim().to_owned(),
            s.trim().to_owned(),
        ))
    });
    assert_eq!(found.len(), 3);
    assert_eq!(
        found[1],
        (
            7,
            "A.α".into(),
            "lemma".into(),
            "A geometric fact.".into(),
            "(x : ℕ) : x = x".into()
        )
    );
    assert_eq!(found[2].2, "private");
}
