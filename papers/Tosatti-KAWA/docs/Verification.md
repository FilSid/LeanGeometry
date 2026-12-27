# Compilation, independent client calls and axiom audit

> Historical record. The [original projects](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md) preserve their own sources, commands and locks.
> Consult the [current import guide](../../../docs/kawa-imports.md) and [kernel replay instructions](../../../scripts/kawa/README.md) for the main library.

The lectures use [arXiv v5](https://arxiv.org/pdf/1508.04823v5) as the source. The original version corresponds to personal branch commit `96c8eaa`. This increment added the potential equation, initial compatibility for the parabolic equation, integration, volume rigidity and analysis of limits. The second batch was commit `edb7814`. Later work added [coordinate shifts, terminal potentials, compactness under rescaling and numerical dimension](NewResults.md) and [independently reviewed the mixed intersection numbers and convergence hypotheses](ReviewLatest.md). See the [checklist](Checklist.md) for scope and the reviews of [Lemma 2.1 and Proposition 6.4](IndependentReview.md) and [§5](MassAudit.md) for checks against the source hypotheses.

## Checks performed

The table preserves the historical build record. For replay use each package's `lean-toolchain` and dependency lock at the checked-out commit.

| Directory | Toolchain | `lake build --wfail` | `lake test --wfail` | `lake test` |
|---|---|---|---|---|
| Repository root | Lean 4.35.0 | Passed, 3322 jobs | Passed | Passed |
| Main lecture package | Lean 4.36.0 | Passed, 6916 jobs | Passed | Passed |
| QinBridge | Lean 4.36.0 | Passed, 12638 jobs | Passed | Passed |

- Independent tests rerun via public entry points totaled 196, with 163 in the main package and 33 in the extension. See the [validation record](ValidationRun.txt) for the full filenames. The outer repository's `python3 .agents/scripts/verify_repository.py` passed.
- The subpackage's `KawaQinTests` checks all local extension declarations. Separate checks through `import KawaQin` for [Lemma 2.1](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/PoissonPublic.txt), [counterexamples](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/Disconnected.txt), [constant trace on components](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/ComponentTrace.txt) and [Proposition 6.4](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/checks/CalabiYau.txt) all passed, using only `propext`, `Classical.choice` and `Quot.sound`.
- The name-by-name scan covered 2628 rows in the main package and 432 in the extension, including 1112 and 220 rows of private declarations, respectively. Checks included `assert_no_sorry`, `#print axioms` and transitive axioms, counting by module and declaration name. See the [main package](axioms.tsv), [extension](qin-axioms.tsv), [main package references](edges.tsv) and [extension references](qin-edges.tsv).
- [Project kernel replay](KernelReplay.txt) read 221 local modules from the import graph, including entry points without declarations. It resubmitted 3060 safe declaration records, including 2203 theorem records, to the Lean kernel in order. Checks covered 84435 transitive constants and found exactly the three axioms above. No local declarations were skipped.

## External dependencies

Both lecture packages pin Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The extension uses only the [specified version of DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f). [Stokes](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Stokes.lean) and [Potential](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/KawaQin/Potential.lean) call the real divergence formula and Poisson equation, respectively. The divergence modules were built first from source, with the rest supplied by the [official release cache](https://github.com/qinz1yang/differential-geometry/releases/tag/v1.0.0). SHA-256 checks covered all four parts and the existing source build outputs were retained. The Lake build of the Poisson target passed. Separate calls checked the full types of both external results and found the same axiom set as in this project.

The bundled `leanchecker` received signal 11 while loading multiple entry points together. Verification switched to Lean's own `Lean.Replay` interface. Project kernel replay and external module replay are separate. The former treats external modules as existing imports while traversing every transitive axiom of the proofs. The external library's import chain is computed separately. A replay without a computation limit consumed excessive resources after checkpoint 760. We stopped it and switched to verification by intervals.

The [external verification results](../scripts/ExternalReplay/results.log) cover all 1383 Qin modules reachable from the three entry points above. Each source file was checked against the pinned commit. The kernel directly replayed 30628 safe declaration records in 1375 modules. Another 8 modules exceeded the computation limit during replay. Independent recompilation of these 8 modules and comparison of the `ConstantInfo` of all 350 safe declarations, including proof terms, found no differences.

Together the two groups contain 30978 safe records with 30815 distinct names. Transitive traversal of all safe declarations, including private auxiliary lemmas, covered 115297 constants and found only the same three axioms. The external library also has 4 compiler-generated `unsafe` and 14 `partial` records, listed separately under Lean's replay semantics. This run did not recompile all of Mathlib from source or count the 8 modules above as direct replay. Separate tests of the portable script covered full axiom traversal, source comparison after exceeding the limit and resumption of replay. See the [run instructions](../scripts/ExternalReplay/README.md).

## Reproducing the results

First follow the [main package instructions](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/README.md) to build, test and verify the main package. Then follow the [extension instructions](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/QinBridge/README.md). The independent scripts read the respective `.lake/audit` outputs. Run the two separate kernel replays from QinBridge.

```sh
export LEAN_NUM_THREADS=1
lake env lean -j1 -s65536 -DwarningAsError=true --run ../scripts/ReplayImports.lean --project-only LeanWorkspace.KAWA KAWANegative KawaQin
lake env python3 ../scripts/ExternalReplay/verify.py
```

The [catalog script](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/catalog.py) generates Markdown from the progress table and checks the dependency table, declaration names and linked line ranges. During generation the [interactive graph script](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/explorer.py) checks 549 declaration names against source lines, 498 nodes and 683 dependency edges. It checks for cycles and missing nodes. The [interface logic test](https://github.com/FilSid/LeanGeometry/blob/a6d0c3930d7b0a6a75501775e6d28d19f2d80874/papers/Tosatti-KAWA/scripts/check_explorer.cjs) uses a local DOM test double, visits every node and checks filtering by status and name. Compilation and axiom checks cannot automatically settle how to interpret the paper's statements. Item-by-item reviews separately record the connectedness convention, volume normalization and missing mathematical hypotheses.
