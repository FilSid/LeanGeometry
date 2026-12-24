# Lean 4.36.0 toolchain migration

This migration covers only the base toolchain and existing dependencies. A separate PR based on this branch handles PaperLib integration. This PR claims no reuse of PaperLib theorems.

| Component | Before migration | Pinned version on the migration branch |
| --- | --- | --- |
| Lean | v4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) | v4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` | Official v4.36.0 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `040e460d13a512f97280ca701265d75f71114490` | Official v4.36.0 `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Qin | `13c41a632efb8fbf93101c8a20f2a9214ab33240` | Same upstream commit. QinCompat in this repository generates the required modules. |
| OpenGA | `91145620382c5e7d138ebaa77f921b316161b95d` | Same upstream commit. OpenGACompat in this repository generates the required modules. |
| EllipticRegularityLean | `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002` | Same upstream commit |

None of the Git branch tips or tags checked for Qin, OpenGA or EllipticRegularityLean pinned v4.36.0. This finding covers only visible references. Historical commits and unpublished branches were outside the search. The root manifest resolves one copy each of Mathlib and TauCeti. The Qin and OpenGA upstream repositories were unchanged.

## Migration after the Q-valued Dirichlet results merged

The main library at [`5d86204`](https://github.com/FilSid/LeanGeometry/commit/5d862040cdb0365c40831940c58e098a3cabc2b2) already includes the interval and variational trace results from [#14](https://github.com/FilSid/LeanGeometry/pull/14) and regression tests from [#15](https://github.com/FilSid/LeanGeometry/pull/15). The initial declaration counts and build records below predate both merges.

- [Metric compactness](../LeanGeometry/GMT/QValued/DLSMetricCompactness.lean) uses the new `UnifIntegrable.add` without the redundant lower bound on the exponent. Both this file and [subcritical compactness](../LeanGeometry/GMT/QValued/DLSSubcriticalCompactness.lean) use Mathlib’s `eNorm` lemma names.
- The [energy estimate for distance probes](../LeanGeometry/GMT/QValued/DLSProbeGradient.lean) derives integrability of the squared norm directly from L² membership of the gradient. TauCeti removed `W1p.integrable_norm_gradient_sq`. The right side of the estimate remains `2 * d + 2 * e`.
- The original proof of the [triangle inequality for matching distance](../LeanGeometry/GMT/QValued/Matching.lean) compiled, but replaying `matchingDist_triangle` from compiled artifacts under 4.36 was too expensive. The proof now explicitly rewrites `p.trans q` as `q ∘ p` before applying the same product distance triangle inequality to the three labelings. The declaration, distance definition and permutation order are unchanged.
- The [dependency check](../scripts/check_dependency_lock.py) verifies direct Git dependencies and packages in use from the [upstream index](upstreams.json), including OpenGA through its local compatibility package. Checks cover repository URL, pinned commit, `inputRev`, Lean version and Mathlib commit. Upstream branch inputs are handled separately from the root project’s pinned commits.

### Checks on the new baseline

In a separate 4.36.0 build directory, the actual commits and URLs of all 13 Git dependencies matched the root lock, as did the upstream locks for Mathlib and TauCeti. After isolating the 4.35 build artifacts, the build unpacked 4,296 artifacts from Mathlib’s official cache. Nine tests each changed a single input to the dependency check. They covered a toolchain downgrade, a missing package, a duplicate name, a floating version, a wrong local path and wrong URLs or input revisions for a direct dependency and OpenGA. All failed as expected.

The strict build `lake build --wfail` (10,886 jobs), `lake test --wfail`, `lake test`, the four independent Gaussian density checks below and repository skills validation all passed. Separate imports of `LeanGeometry.GMT.QValued` and `LeanGeometry` verified the competitor energy comparison, zero energy for the same-endpoint path and the Sobolev bound for the endpoint counterexample. The audit examined 741 declarations across the 72 Q-valued modules, including private and internal declarations. Traversal of types and proof bodies reached 58,316 distinct constants. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

In this environment the batch run of `leanchecker -v LeanGeometry.GMT.QValued` exited abnormally with status 139. The retry started a separate Lean process per module, imported `LeanChecker` and called the same `replayFromImports`. Checking each exit status and the module list confirmed that all 72 modules passed kernel replay. The revised `Matching` also passed `lake env leanchecker -v LeanGeometry.GMT.QValued.Matching`.

For each version, the audit loaded all 702 library modules and checked transitive axioms with `Lean.collectAxioms`, deduplicating by declaration name. Version 4.35 had 4,413 noninternal declarations. Version 4.36 had 4,412 after ordinary imports. Every shared declaration had the same defining module, universe parameters and axiom set. The difference was again `planarCrosscutDomain.eq_def`. When referenced on demand, its type fingerprint and axiom set matched the old version. The [migration test](../test/LeanGeometryTests/ToolchainMigration.lean) retains the original call.

Of the shared declarations, 3,916 had identical raw type fingerprints. A separate node-by-node comparison of compiled types distinguished explicit, implicit and typeclass arguments, matched the renamed operations and instances for set and finite set unions and intersections and the rename to `NNNorm.nnNorm`, and ignored differences in internal binder names. The type structures agreed for 4,380 declarations. All 32 remaining cases were compiler-generated `*.mk.sizeOf_spec` declarations. The review found no added hypotheses or changed conclusions in the library’s mathematical statements.

## Initial migration baseline

At `5ffad9f7ffd68ae53101c82b76265fc7ca5d0a9d` the Lean and Lake version checks, skills validation, `lake build --wfail` (5,051 jobs) and `lake test --wfail` all passed. The compiled public root and a supplementary scan of non-root modules yielded 4,201 distinct noninternal declarations, using only standard axioms. The record includes each old declaration’s name, type fingerprint, universe parameters, defining module and transitive axioms. Type fingerprints flag migration effects. They cannot establish mathematical equivalence on their own.

## Initial migration verification (`eebf8f7`)

### Dependencies and cache

The update ran `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` on the official v4.36.0 Linux release. The root lock contains 13 Git revisions and two local adapters. Each checkout SHA was checked, and both upstream locks for Mathlib and TauCeti matched the root manifest in full. During the update, each local package reported that it lacked a separate manifest. The root lock still resolved both packages without creating a second dependency set. The 3,900 Mathlib modules used in the previous workspace and still present in the new version served as roots for the official cache download. It fetched and unpacked 4,257 transitive artifacts. The cache step took about 38 seconds in this single run.

### Compatibility fixes

- The official TauCeti release moved the first variation of curves to `FirstVariation.Basic`. It retains the formula and existing calls for `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_energy`. The new version derives the C¹ tangent bundle structure from the C² manifold instance, dropping the separate `ContMDiffVectorBundle` parameter. Downstream calls passing all instances explicitly by position need adjustment.
- QinCompat and OpenGACompat retain the upstream Git pins and module compatibility patches and regenerate modules from the original Git objects. The metric, connection and varifold patches now use `contMDiffAt_section_iff` and `add_apply`. The Qin topology patch also handles case labels in strong induction, list-indexed unions, continuous maps and type inference in local rewrites. It marks classical set definitions that cannot generate native code as `noncomputable`.
- The MaterialBankGerm criterion uses Mathlib’s eventual equality of sets. Mathlib 4.35 uses pointwise equality of membership propositions and 4.36 uses pointwise logical equivalence. Each implies the other. The migration test exercises this correspondence on the actual setoid, going beyond a name check.
- Compatibility changes in this project affect only proof bodies, imports and code generation annotations on classical set definitions. The annotations preserve Lean types and defining equations. New Mathlib aliases replace measure evaluation and summation lemmas. Explicit types on some set inclusions prevent unresolved types at projections `.1` and `.2`. Ineffective negation pushing was removed.

### Build results

On the separate migration branch, Lean 4.36.0 and Lake 5.0.0-src+611c117 completed `lake build --wfail` (10,310 jobs), `lake test --wfail` and `lake test`. The rebuild isolated old artifacts. Subsequent fixes reused successful builds from the same version. Tests continued to call the original public interfaces for metrics, connections, variations, GMT, Q-valued maps, Huisken, Ilmanen and endpoint density. The statements and hypotheses remained unchanged. Tests of the expected interfaces in the old path library were retained.

### Public declarations, axioms and compatibility

- The old compiled environment contained 4,201 declarations. Ordinary imports materialized 4,200 in the new version. The remaining declaration, `planarCrosscutDomain.eq_def`, is generated by Lean and remains discoverable and applicable on demand under its original name. Both an independent import and the full regression suite exercise it. The comparison found no other differences in compiled declaration names or defining source modules.
- Transitive axiom sets matched for each of the 4,200 materialized declarations. Each set is a subset of `propext`, `Classical.choice` and `Quot.sound`. The audit used `Lean.collectAxioms`, the collector behind `#print axioms`, and also ran `#print axioms` on key declarations. The data comes from the compiled environment. A text search for `sorry` would not provide this information.
- Raw type fingerprints matched for 3,708 declarations. The remaining 492 were checked using four specific upstream spelling changes. The new `max/min` on sets and finite sets correspond to the old `Union.union/Inter.inter`, and `NNNorm.nnNorm` corresponds to the old `NNNorm.nnnorm`. These exact mappings recovered the original fingerprints for 460 declarations. The remaining 32 were compiler-generated `*.mk.sizeOf_spec` declarations outside the mathematical statements. This structural comparison of compiled expressions supplements mathematical review.
- In the source, the only change to the spelling of a theorem statement replaced local notation with the same set formula. The other edits involved proofs, imports, noncomputability annotations and equivalent expansions of local notation. Specific checks of the frozen ordinary and rescaled Huisken monotonicity formulas, corrected Ilmanen Theorem 3 and endpoint Gaussian density on a half-open time domain confirmed that the mathematical statements, parameters, endpoints and constants were preserved. A new test checks both directions of the equivalence for the actual `MaterialBankGerm` relation under the change to eventual equality of sets. Formalization coverage remains unchanged.

Run the verification commands from the repository root.

```sh
lean --version
lake --version
python3 scripts/check_dependency_lock.py
python3 .agents/scripts/verify_repository.py
lake build --wfail
lake test --wfail
lake test
lake env lean -DwarningAsError=true test/independent/GaussianAxioms.lean
lake env lean -DwarningAsError=true test/independent/InitialGaussianAxioms.lean
lake env lean -DwarningAsError=true test/independent/GaussianDensityPublic.lean
lake env lean -DwarningAsError=true test/independent/InitialGaussianPublic.lean
```

If the next stage introduces PaperLib, it should retain the same Mathlib and TauCeti lock. Bridging its mathematical interfaces and auditing its axioms are outside this PR.
