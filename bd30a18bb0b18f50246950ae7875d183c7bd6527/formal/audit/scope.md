# Independent review of the mathematical scope

**No omitted public target or separate package claim found.** I compared
Git trees from base and merge base `2b22c85444be823e052204b37bd1d9298de13c69`
to `bd30a18bb0b18f50246950ae7875d183c7bd6527` before consulting the
[archived inventory](https://github.com/FilSid/LeanGeometry/blob/b94bde9d07584185fc43d3d9b4d7f069cd7840eb/bd30a18bb0b18f50246950ae7875d183c7bd6527/scope66.tsv).
I reviewed scope from source and archived evidence. I did not run Lean,
issue certificates or check hosted CI.

## From the diff to the claims

The 132 commits change 287 paths, with 116 additions and 171 modifications.
The 177 Lean files comprise 57 under `LeanGeometry/`, the root entry,
117 under `test/`, Starter and the proof dependency inspector. The other
110 comprise 36 agent files, 22 scripts or supporting files, 20 paper files,
10 docs, seven root files and five each under GitHub, examples and roadmap.

I compared explicit public names and their defining paths on both sides.
All **102 additions in 25 modules** match the table by name and import.
They comprise 72 theorems, 28 definitions and two structures. The new
transfer theorem joins 101 earlier declarations. Groups 23–25 also cover
the existing local `CovariantDerivative.trivial_contMDiff` instance, Mathlib's
`MeasureTheory.Measure.restrict_map` and `norm_tangentSpace_vectorSpace`, and Tau Ceti's
`CovariantDerivative.trivial` and `trivial_apply`. Each upstream use retains
its import. This gives **103 local targets and four upstream uses over
27 imports**. All 27 application files match their original evidence bytes
and import the indicated LeanGeometry module. Historical review names and
certificate providers agree. The sorted 107 lines including final newline
have SHA-256 `34960e1f5c4ddea8c534ceae786e8a18b34d55beafefc5a621dde5d113dc28fd`.

The [other 32 paths](https://github.com/FilSid/LeanGeometry/blob/b94bde9d07584185fc43d3d9b4d7f069cd7840eb/70cde24f2620bbc169cbec83bab87d159147cfd9/history/files.tsv)
are exactly the complement. I counted 21 import entries, three import-only
edits, one file giving up two declarations, five destinations and two
in-place private proof edits. Fourteen explicit public names moved. The cover,
general flow and material blocks agree verbatim. Both moved variation files
and both Ilmanen files match after the same private cutoff continuity proof
replacement. The seven intermediate density results from `38a18a5` occur
once in group 18 under Stationary. Historical environment tables record 123
matching names, 51 with changed owners including generated names. Only
`GMT.lean` among the 32 changed since that comparison, adding transfer.
Static public import traversal retains the old root and Q-valued closures
(1,395 to 1,417 and 486 to 493). Three callers reach the new material
variation module without the old path, which remains directly importable.

## Checks and limits

The five commits after `2eec32e` touch 11 existing paths. `9b7e276` and
`cecc01f` revise shared worktree recovery, `4bf8d30` consolidates PR
identity checks, `ff3cccf` clarifies the conditional tangent and slice
experiments, and `bd30a18` updates installation and scope guidance. No
Lean or package inputs changed since `0e54ddf`. All 90 local modules
reachable from groups 1–26 agree with `f919e7f`.

- The test driver imports all 126 test modules directly or transitively. The
  93 edited clients preserve their bodies. The driver adds 22 clients
  with 46 examples and 30 test-local theorems. All 72 new public theorems
  have registered `assert_no_sorry` checks. The independent library audit
  scans all 1,538 library modules. Positive integer drops are tested on
  linear hyperplanes. The slice test uses pushed-forward material area,
  and transfer assumes a tangent on the piece. Embedded image area equality,
  general almost-everywhere tangent existence and smooth-to-Brakke passage
  remain open.
- Root CI checks 16 indexed imports. Supplement it with the 27 mathematical
  applications, the six Lean blocks in project documentation, the transfer
  root and no-inclusion probes, and four independent files omitted by the
  script (`GaussianAxioms`, `GaussianDensityPublic`, `InitialGaussianAxioms`,
  `InitialGaussianPublic`).
- Path classification yields 58 main, three Starter and 226 other paths.
  Starter requires its own downstream build, tests, client, axiom probe,
  root Mathlib-only run and combined log with digest. Its strict positivity
  example requires positive weight and time strictly before the pole.
- Root, KAWA and QinBridge all require verification. The compatibility
  packages, locks, paper Lean sources and paper stdin clients are unchanged.
  Recursive audit discovery changed. The archived head's audit-only runs
  skipped the 163 and 33 paper clients. Run both full suites under their
  own locks, parent first, and compare all four audit tables.
