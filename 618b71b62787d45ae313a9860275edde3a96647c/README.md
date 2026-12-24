# Homepage and corrections review · P6.5.1 and P6.5.2

[Source at 618b71b](https://github.com/FilSid/LeanGeometry/tree/618b71b62787d45ae313a9860275edde3a96647c) · [README](https://github.com/FilSid/LeanGeometry/blob/618b71b62787d45ae313a9860275edde3a96647c/README.md) · [Errata](https://github.com/FilSid/LeanGeometry/blob/618b71b62787d45ae313a9860275edde3a96647c/ERRATA.md)

This record covers academic presentation and example reproducibility. It grants no new theorem certification, source-wide endorsement or release approval. The changes since `0e54ddf7f9ff3d4f597a0c61edd40f318bef12c2` are confined to eight Markdown files. The existing mathematics, dependency locks and checks are unchanged.

## Independent readings

Separate agents examined the edited pages against the local sources. The reports name the revisions reviewed and retain the intermediate findings. They are independent readings of the documentation, with no claim of a new human literature review.

- [Flow and GMT](review-flow.md) checked the sign, domain, codimension, terminal time, normalization and scope of the corrected estimate.
- [Q-valued maps and Hirsch](review-q.md) checked the interpretations of the authors’ errata, the neighborhood quantifier in White's result, the witnesses and the client links.
- [KAWA and Qin](review-k.md) checked the paper and matrix examples, geometric limitations, exact input versions and contribution boundaries.
- [First-time contributor](review-reader.md) followed the example, transfer result, licensing links and contribution path.

From the reader's revision `8fee06a` to the recorded source, only the errata page changed. Nine links now target the corresponding rendered headings and the KAWA potential statement specifies the order of the quantifiers. The linked historical source records retain their original scope.

## What was exercised

Lean 4.36.0, an existing Linux workspace, warm dependencies and three Lean threads. All listed checks completed successfully. These checks establish that the advertised calls work with the recorded inputs. They do not establish cold-build provenance.

1. From the root run `lake build --wfail LeanGeometry LeanGeometryTests`, then the root `LEAN_CHECKS` body of [ci_project.sh](https://github.com/FilSid/LeanGeometry/blob/618b71b62787d45ae313a9860275edde3a96647c/scripts/ci_project.sh) in one `lake env`. [Build](checks/build.log) · [audits and clients](checks/math.log). The transitive audit checked 23,919 declarations, including 14,960 private declarations, in 1,538 modules. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The knowledge-map check verified 16 topic imports. These numbers describe verification coverage.
2. Run the two shell commands in the README. The [starter](checks/starter.log) reused the existing Mathlib cache. Save the two complete Lean blocks as `Nonnegative.lean` and `Home.lean`. The first passed with `lake -f examples/starter/mathlib.toml --wfail lean Nonnegative.lean -- -DautoImplicit=false -DwarningAsError=true` (no output). The second passed with `lake env lean -DautoImplicit=false -DwarningAsError=true Home.lean`. [Signatures](checks/home.log). For each [topic probe](checks/imports.txt), start a fresh module importing `LeanGeometry.` followed by the first field and use `#check @` on each subsequent name. [Output](checks/topics.log).
3. The [lock](checks/lock.log), [import registration](checks/imports.log) and [skills](checks/skills.log) checks ran with `python3 scripts/check_dependency_lock.py`, `python3 scripts/check_imports.py` and `python3 .agents/scripts/verify_repository.py`. The root manifest and toolchain were unchanged.
4. In a source-matched copy of `papers/Tosatti-KAWA` run `lake build --wfail KAWALecture KAWATest`. In `QinBridge` run `lake build --wfail --no-build KawaQin KawaQinTests`. The first bridge attempt lacked compiled DifferentialGeometry inputs and was stopped during dependency compilation. The status check used an existing build at the clean, locked upstream commit `260d78bde1734eea2c25ed8b015c254d680f481f`. [Parent](checks/KAWA.log) · [bridge status](checks/KawaQin.log).
5. In each paper directory invoke `lake env lean -DwarningAsError=true --stdin` separately on the following files. [Parent clients](checks/paper-clients.log) cover `checks/Collapse.txt`, `review/negative-exports.txt`, `checks/TraceDet.txt` and the [vertical trace probe](checks/Vertical.lean). An initial file list assumed a separate VerticalBlock test. There was no such file, so the public declaration was tested directly. [Bridge clients](checks/bridge-clients.log) cover `checks/PoissonPublic.txt`, `checks/Disconnected.txt` and `checks/CalabiYau.txt`. These are selected clients, not a full kernel replay of either paper project.
6. A [link pass](checks/links.log) parsed the two landing pages and two flow pages with remark-gfm and remark-math, checked relative paths, line ranges, heading fragments using github-slugger and inbound Markdown references. The log fields `nl`, `na`, `ex`, `nm`, `rev` and `tab` denote local links, fragments, external links, formulae, reverse references and rows per table including headers. External links were counted separately. [Local rendering](checks/layout.log) used KaTeX, GitHub Markdown CSS and Chromium at 1180 and 390 CSS pixels. The narrow view can scroll inside code blocks and some paper tables and equations. The page itself fits. These logs predate publication.

## Sources and editorial choices

The project pages below were consulted at the given commits. Formal Papers and PaperLib share one README.

| Project | Design applied here |
| --- | --- |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/blob/b9095a9f31018f31a400966fcb15703a24e3623b/README.md) | Separate the first experiment, downstream use and contribution paths. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/blob/60d20a3f9e61779462285003ca03dae654693043/README.md) | Explain review and distinguish ongoing research from results. |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/blob/6dd67a89b48d42cb9023f599d9554b65ef5cd032/README.md) | Give scope warnings and treat a paper project separately from reusable mathematics. |
| [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/README.md) | Link named results to actual sources and imports. |
| [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT/blob/86225c8a025d5407116db2fa120845c56600b885/README.md) | Keep the research goal visible while distinguishing open work. |
| [teorth/pfr](https://github.com/teorth/pfr/blob/eccd919605d9dd25c99bd6c7115b1f0f4c9b5531/README.md) | Give concrete mathematical statements with a path to their sources. |
| [aosunmath/GMT-stack](https://github.com/aosunmath/GMT-stack/blob/6d830a85434f518f8bd2530f71eeeea850a550eb/README.md) | Connect topics and paper references using stable identifiers. |

The project source comparisons, including the cited De Lellis–Spadaro errata sheet, supply the passage readings. The current environment denied direct access to the primary literature and author pages. The [arXiv metadata mirror](https://github.com/tamnd/arxiv/tree/e8cb5df247e0be403f5989ce429cca249ead7178/metadata) lists 0803.0060v4, 1402.2559v1, 1508.04823v5, 1302.6545v2 and 2601.21133v1 as the respective highest versions in that snapshot. A bibliographic match cannot verify a correction or a later author response. Recheck those texts before making claims about the latest edition. See the source-specific discussions for remaining mathematical and review limits.
