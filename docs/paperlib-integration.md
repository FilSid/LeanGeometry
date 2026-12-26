# Native PaperLib integration and first audit

The original integration used [toolchain migration PR #12](https://github.com/FilSid/LeanGeometry/pull/12) at
`eebf8f75653b4b01358e90c4f026ad16ba46bd18`. The subsequent review used
[`main` at `892ba9c`](https://github.com/FilSid/LeanGeometry/commit/892ba9c3b8698e59377254e2e1216aedaab64ea3) after #12, #14 and #15. Lake's Git dependency
`FormalPapers` supplies Google DeepMind's [PaperLib](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886/PaperLib)
without a fork or vendored sources. LeanGeometry keeps its root, topic modules, paper results and Skills.
Import PaperLib modules explicitly alongside LeanGeometry. The root does not re-export them. The integration added no new paper theorem.

## Dependencies and reproduction

For an upgrade, check the [seven imports and their applications](../test/LeanGeometryTests/PaperLibSmoke.lean) first.
The main library also directly imports `MinimalSurface.SubmanifoldMeanCurvature` and
`Geometric.VarifoldExcess`. The [checkout script](../scripts/prepare_paperlib_checkout.py) uses the pinned Lean parser on headers in the library, tests, independent clients and starter, then follows imports through upstream Git objects layer by layer.
It selects these two modules even if upstream ceases to import them transitively.
Check all nine paths and the sparse checkout against actual use whenever the lock changes.
Run `git --no-lazy-fetch ls-tree -r --name-only <rev> -- PaperLib` upstream
to inspect locally available trees. For missing objects in a partial clone, fetch the candidate commit in a separate directory
before deciding whether paths exist. This avoids per-file downloads.
PaperLib [reduced public exports during 4.36](https://github.com/google-deepmind/formal-papers/commit/658b2fbcb57f796710fef90180ea45e5f169d282).
The [public 4.37 revision](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Geometry)
lacks `BrakkeFlow.IntegralBrakkeFlow`, `GeometricFlow.MeanCurvatureFlows` and
`Riemannian.SubmanifoldVariation.FirstVariation`. Our pin still supplies all three.
Checkout and lock checks locate the direct dependency by repository URL and verify the exact revision.
If a module is missing locally, search that revision with `git grep` first. A sparse checkout can hide it.
Find an imported declaration's module with Beam's definition lookup or `Lean.findModuleOf?`.
Locate its source with `lake --json --no-build query +Module.Name:lean` and replay the original application through an isolated import. Check time endpoints in particular.

The [mean curvature interface](../LeanGeometry/Compat/Immersion/MeanCurvature.lean) converts between diagonal sum
and average in the same frame, including dimension zero. Follow the source convention.
Changing second fundamental form models also requires comparing metrics, normal projections, signs and classes of variations.

- Lean 4.36.0, compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Lake `5.0.0-src+611c117`.
- Added `FormalPapers = 91adefe6461210c45db016e24d90cbff62062886`
  with transitive dependencies `cslib = 22b39634cb3dc80d829683ad1f65c5680b722309` and
  `«cslib-frontier» = 3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`.
- The previous 15 pins are unchanged, giving 18 total. Single copies of Mathlib and TauCeti at
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` respectively.
- CI uses optional Git sparse checkout for 48 original modules reached recursively from nine direct imports. Lake reads the native dependency and pinned manifest.
  The script leaves existing checkouts alone. To import more modules, expand the sparse checkout or use the full tree.
  This saves disk space without modifying compiled modules or maintaining a separate package or mirror.

```sh
python3 scripts/check_dependency_lock.py
lean --version
lake --version
python3 scripts/prepare_paperlib_checkout.py # Optional if there is room for Lake's full checkout
lake exe mathlib/cache get
lake build --wfail
lake test --wfail
lake test
lake env lean -DwarningAsError=true test/independent/PaperLibImports.lean
```

Two upstream packages provide a `cache` executable. In this graph `lake exe cache --help`
selected FormalPapers' full-library cache. Qualify `mathlib/cache` to fetch the official Mathlib cache
without downloading the entire PaperLib cache for a 48-module probe.
A targeted `lake exe mathlib/cache get Mathlib.Analysis.Calculus.Gradient.Basic` fetched and unpacked one object from the official service and reused 2,518.

## When public modules disappear

Look first for equivalent results in the candidate tree and its pinned Tau Ceti and Mathlib.
Extract narrow clients from the [original joint test](../test/LeanGeometryTests/PaperLibSmoke.lean) to distinguish the following requirements.

| Former module | Application to preserve | Missing modules in each tree examined, including this one |
|---|---|---:|
| `IntegralBrakkeFlow` | Restrict from `I` to `J ⊆ I`, retaining time quantifiers and integrality | 3 |
| `MeanCurvatureFlows` | Shrinking sphere strictly before extinction with `r² = R² − 2nt` | 8 |
| `SubmanifoldVariation.FirstVariation` | Derivative of total induced volume under general variations, retaining the minus sign on the integral | 1 |

Comparing our pin with the [reduced 4.36 tree](https://github.com/google-deepmind/formal-papers/tree/a3e4347d2b7bb56d2ce731b661b1faa28e080304)
and the [4.37 revision](https://github.com/google-deepmind/formal-papers/tree/147a587fa6107c25dde3dc9ec88d9af9872530c8),
the missing files in the three old closures were disjoint. These counts restore whole modules. Individual results may need fewer files.

For a migration experiment, compare the candidate and old lock by path in isolation. Verify complete Git trees and blobs first.
Use `git archive <old-pin> -- <paths…>` in an empty directory only for files confirmed absent. Preserve provenance and licenses.
Keep all surviving new files when combining sources, reparse imports and check locks.
Build strictly in a fresh directory without old PaperLib or client artifacts. Recheck conversions, isolated imports, applications and transitive axioms.
In ordinary use the sparse checkout accepts only one lock and fails on missing imports.

The 4.36 copy passed with 36 candidate and 12 restored modules.

In 4.37 the package became `PaperLib`. An isolated copy of `147a587` kept 36 new modules
and restored 12 old ones. Eleven needed edits beyond import changes. The trial reused
Tau Ceti 4.37's [Jacobi initial value existence theorem](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Geometry/Manifold/Riemannian/Jacobi/Existence.lean#L101)
and [trace formula for bilinear maps](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/InnerProductSpace/Trace/Basic.lean#L105).
Pointwise equality of induced metrics supplied the neighborhood equality needed for the connection formula, retaining general variations.
All three original applications passed. Reversing time inclusion, including extinction and dropping the minus sign each broke the corresponding proof.
With the joint test's root import narrowed to `LeanGeometry.Imports.Bundles`, ownership and axiom checks passed too.
This trial did not cover the full 4.37 root.

Recheck the [original mean curvature client](../test/LeanGeometryTests/ImmersionMeanCurvature.lean) too.
On 4.37, a private import may make `IsManifold.one_of_two` available only on the definition side.
For dimension zero compute dimension via the linear equivalence in `tangentSpaceCastModel` to avoid exporting another instance.
This passed the original tests on 4.36 and 4.37.

After finding new paths, retire an old dependency only once the replacement supports the original applications under all their hypotheses.
A formal switch still requires independent acceptance.

## Scope and storage measurements

The pinned tree contained 168,082 Git blobs totaling 5,297,518,517 logical bytes. The local shallow pack took about
1.1 GiB. Full checkout hit ENOSPC on a constrained disk. Sparse checkout materialized
3.0 MiB of PaperLib sources while retaining the full shallow object store. The build does not depend on separate annual paper repositories.

The 48 PaperLib files describe the checkout. The full Lean closure is larger.
Source headers and the Lean environment showed that the seven imports also reached 4,423 Mathlib and 1,302 TauCeti modules.
Neither cslib nor cslib-frontier appeared in these geometric import chains.
Prerequisites dominated cold builds. For instance, smooth MCF reaches
TauCeti singular homology through immersions with boundary and topological invariance of boundary. The default library entry avoids importing this entire chain.

PaperLib's [official cache module index](https://storage.googleapis.com/formal-papers-cache/modules/google-deepmind/formal-papers/tc/leanprover--lean4---v4.36.0/91adefe6461210c45db016e24d90cbff62062886.jsonl.gz)
and revision manifest both returned HTTP 200 at the pinned SHA (about 6.1 MB and 5.1 MB). The index listed 84,019 modules.
We requested only the 48 corresponding artifacts and verified every SHA-256 against the revision map.
A cold download transferred 8,140,614 bytes in 25.2 seconds. Isolated extraction yielded 48 `.olean` files,
with 176 MiB of total output in about 0.36 seconds. CI does not require a full cache.
These measurements are separate from the source builds below.

## Seven native modules and their mathematical scope

[PaperLibSmoke.lean](../test/LeanGeometryTests/PaperLibSmoke.lean) exercises the declarations.
Each call uses the actual objects and hypotheses. Assuming an intermediate step does not establish the corresponding theorem.

1. **`MeasureTheory.Geometric.ProjectionGrassmannian`.**
   `isCompact_projectionGrassmannian` proves compactness of rank-k orthogonal projections in a finite-dimensional real inner product space.
   These are bounded linear endomorphisms. Rewriting directly in the OpenGA Grassmannian requires a comparison.
2. **`MeasureTheory.Geometric.Varifold`.** The native API needs a conversion for joint use.
   `IsVarifoldOn.varifoldWeight_eq_map_fst` uses concentration to identify the restricted weight with projection to position.
   OpenGA uses regular measures on positions paired with `Grassmannian E k`. PaperLib pairs positions with linear endomorphisms
   and requires concentration on the projection Grassmannian. A comparison must check Borel maps between plane models,
   pushforwards, local finiteness and compatibility of weights.
3. **`Geometry.BrakkeFlow.IntegralBrakkeFlow`.** Use the density tools with the stated flow definition.
   Zero flow has zero density. Integral Brakke flows restrict to time subsets. The scale-ratio limit lemma assumes monotonicity and concludes in `ENNReal`.
   It does not derive monotonicity or finiteness from Brakke's inequality and cannot replace finite endpoint density for smooth flows.
   Equivalence to external formulations involving a.e. slices, local curvature energy and endpoint inequalities was not audited.
4. **`Geometry.GeometricFlow.MeanCurvatureFlows`.** The shrinking sphere is directly usable.
   In Euclidean ambient spaces satisfying the dimension hypotheses, the square-root radius family solves the full velocity equation before extinction.
   Upstream `IsSmoothMeanCurvatureFlowOn` equates the entire material velocity to the induced mean curvature vector.
   LeanGeometry's normal velocity formulation allows tangential reparametrizations. A rotating sphere parametrization
   distinguishes these conditions for a fixed parametrization.
5. **`Geometry.Riemannian.SubmanifoldVariation.FirstVariation`.** Unweighted volume variation.
   `hasDerivAt_inducedTotalVolume_univ` assumes a compact Hausdorff source without boundary, a finite-dimensional real inner product target and a jointly smooth family on all real times and space with every slice an immersion. The volume derivative is minus the integral of the inner product of velocity and induced mean curvature vector.
   Check normals and signs when comparing with signed scalar H. The formula gives no Gaussian weight, backward kernel or half-open endpoint conclusion.
6. **`Geometry.GeometricFlowsMinMax.VarifoldMonotonicity`.** The plane Gaussian example
   uses subspace dimension k, positive scale and normal distance from center to plane.
   A separate test verifies monotonicity in radius of normalized open-ball mass for a static varifold when the closed ball lies in the stationary region.
   This is distinct from Huisken monotonicity in time.
7. **`Geometry.Riemannian.SecondFundamentalForm`.** Symmetry is available directly.
   PaperLib defines `TauCeti.Manifold.manifoldSecondFundamentalForm_symm`
   using the normal component of the ambient covariant derivative of pushed-forward fields. It gives symmetry
   in the two tangent inputs for a C² map at a point of a Hausdorff source manifold without boundary.
   Equivalence of the induced metrics and signs with Qin or LeanGeometry requires a separate comparison.

Only results whose statements and sources were checked qualify here. This stage did not require all these comparisons.

## Additional axioms

PaperLib's `megatheorem` relies on a private extra axiom that `assert_no_sorry` alone need not detect.
Tests also run `#print axioms` and check transitive dependencies individually, allowing only
`propext`, `Classical.choice` and `Quot.sound`. For instance,
[`allard_epsilon_regularity`](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Geometry/GeometricFlow/AllardRegularity.lean#L988)
is declared by `megatheorem`. Neither it nor its consequences are admitted as project results.
Recheck axioms and mathematical interfaces after changing pins, expanding imports or adding candidates.

## A single trivial connection

The old root obtained `CovariantDerivative.trivial` and `trivial_apply` from QinCompat.
PaperLib's curvature evolution imports brought in the same names from TauCeti. Importing
`LeanGeometry.Imports.Bundles` and `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial`
in either order failed at load time in the old minimal example.

TauCeti is now the sole provider. Replace
`CovariantDerivative.trivial I M F` with `CovariantDerivative.trivial (I := I) (M := M) F`.
Name `I` and `M` in direct calls to `trivial_apply` too. The old Qin adapter exposed the body via `@[expose]`.
In a `module` client the following equation used to hold by `rfl`. Now use the evaluation theorem explicitly.

```lean
module
import LeanGeometry.Imports.Bundles

variable {𝕜 E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (σ : M → F) (x : M) (v : TangentSpace I x)
example : CovariantDerivative.trivial (I := I) (M := M) F σ x v =
    mvfderiv (I := I) σ x v := by
  rw [CovariantDerivative.trivial_apply]
```

Replace `QinCompat.Geometry.Connection.Trivial` with `LeanGeometry.Imports.Bundles`.
Qin's `trivial_contMDiff` now concerns the same TauCeti connection over general nontrivially normed fields with
`IsManifold I 1 M`, retaining its greater generality than the real C² case. Separate regressions check evaluation and
general smoothness. A joint client imports the seven PaperLib modules and the actual `LeanGeometry` root.

## Joint imports in legacy files

The `module` test passed but dropping the header caused collisions in both orders. Loading dependencies fully exposed both QinCompat and TauCeti versions of `Convexity.StdSimplex.contractibleSpace` and `Convexity.StdSimplex.locallyPathConnectedSpace`.

The [local Qin adaptation](../external/differential-geometry/MODIFICATIONS.md) changes only the names and priorities of these two finite-index instances, retaining hypotheses and proofs. TauCeti's contractibility instance also covers infinite nonempty indices. After `lake test` the [legacy import test](../test/independent/PaperLibImports.lean) loads the entire joint test module and checks contractibility for nonempty infinite indices, local path connectedness for empty indices and both Qin proofs by name.

## Independent review on `892ba9c`

- All 15 earlier Lake pins were unchanged. The 16 Git URLs and actual revisions matched the root lock, as did the dependency pins of FormalPapers, Mathlib, TauCeti, cslib and cslib-frontier.
- Regenerated 119 modules without the old Qin build directory and confirmed no old connection source or artifact remained. Reused official Mathlib cache and existing builds, compiling all 48 PaperLib modules from source. Passed `lake build --wfail` (11,076 jobs), `lake test --wfail`, `lake test`, four independent Gaussian density checks and the legacy joint import. Both import orders also passed directly for the root and seven modules.
- Across 702 LeanGeometry modules, all 4,412 distinct non-internal declarations on main retained type fingerprints, universe parameters, defining modules and transitive axioms. One former QinCompat declaration, `CovariantDerivative.trivial_contMDiff`, moved into the library. See above for external connection and simplex instance changes outside this count.
- Traced types and proof dependencies of 4,854 declarations from 48 PaperLib modules plus the three connection declarations. The 96,127 distinct constants used only `propext`, `Classical.choice` and `Quot.sound`. The allowlist rejected a temporary theorem indirectly using an extra private axiom. This covers only the examined import chain.
- Lean's `replayFromImports` passed module by module on 57 modules including 48 PaperLib modules, two related to connections, the Qin standard simplex module, the library entry, two test entries and three key literature modules.

## Initial build evidence at `1c1cb57`

- Built all 48 PaperLib files from unmodified source with `lake build --wfail @FormalPapers/+PaperLib.Path:olean ...` on seven targets. The 12,139 Lake jobs took 24 minutes 24 seconds, reusing stage-one local and Mathlib caches with PaperLib and new prerequisites built for the first time.
- After unification `lake build --wfail` (10,510 jobs), `lake test` and `lake test --wfail` (test closure 14,404 jobs) all exited 0. Four independent Gaussian/initial-density checks also passed with warnings as errors.
- A single file imported `LeanGeometry` and the seven PaperLib modules, applied ten upstream declarations and checked that TauCeti defined the trivial connection. All ten plus `trivial`, `trivial_apply` and `trivial_contMDiff` depended only on the three standard axioms. The original test also used the retained smoothness instance over general fields with `IsManifold I 1 M`.
- Compared with the PR #12 root snapshot, 4,197 common exports had matching type fingerprints and transitive axioms. The new connection regularity proof belongs to this library. Two Lean-generated `.congr_simp` cache entries ceased to be attributed to their former LeanGeometry modules without removing or changing mathematical interfaces.
