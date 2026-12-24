# Ilmanen 1995 · S51-M1 migration review

> **Next migration.** Formalization remains in progress. Resume research after
> the architecture work. Follow the [six-step plan](../roadmap/README.md#gradual-ilmanen-migration)
> for subject imports, compatibility, extraction, migration, testing and naming.
> The historical comparison below remains tied to its original commits.

This comparison fixes the reconstructed R50 tree, the R51 port and the R52 handoff. It checks declarations and their scope across all three snapshots. The [research log](research-progress.md) lists the mathematical steps still needed for Theorems 1, 2 and 4 of the paper. Reviewing the port does not certify the full theorems.

## Sources and limits of reconstruction

| Snapshot | Git reference | Lean | Mathlib |
| --- | --- | --- | --- |
| R50 | Tree `cf9457abaefe8c218223a21763122ad5551f5ecf` reconstructed on [C2](https://github.com/FilSid/LeanGeometry/commit/1d5b090a1a077300c95c2a60db07815d7dd20863) | 4.35.0 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| R51 | [e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd](https://github.com/FilSid/LeanGeometry/commit/e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd) with parent `3c10786a2b51eedcb78de251fd66b17dc396a35d` | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| R52 | [f033c9db3ead20591d95fa4820be4c47d3771b08](https://github.com/FilSid/LeanGeometry/commit/f033c9db3ead20591d95fa4820be4c47d3771b08) with parent R51 | 4.36.0 | Same as R51 |

The reconstruction started from a clean C2 checkout and followed the “Round fifty, prescribed subsequence” section of the private R50 backup identified in the handoff. For each of 128 files, the UTF-8 bytes inside its code block were checked against the listed SHA-256. Concatenating the 9 diff blocks in their original order gave SHA-256 `e306f635e1f266c3c33cf6c929e3097089e917728e861075565e4454dd349c5b`. The patch passed `git apply --check --whitespace=error-all` and was applied with the same whitespace policy. Running `git write-tree` with a separate index recorded a tree differing from C2 in 151 files, with 26,248 insertions and 39 deletions. The R50 evidence extends only to this reconstructed tree. No original R50 author commit could be identified. The private backup is absent from the repository. Without it, one can recheck R51, R52 and the tabulated hashes, but cannot independently reconstruct R50.

## Scope of comparison

The [declaration inventory](ilmanen-migration.tsv) uses fully qualified Lean names as keys. Each row gives the module and declaration line in each of the three versions. A `-` indicates a compiled constant with no source location. The `root` rows are the 28 items in the [R51 axiom client](https://github.com/FilSid/LeanGeometry/blob/e5193b7f2cea1d15e5dc74c5c9a7c43f769710fd/test/independent/IlmanenFlowAxioms.lean). The `source` rows are other declarations with source locations. The `dependency` rows are other project declarations reached recursively through types, definition bodies and constructors. Local notation and generated proof helpers do not count again as handwritten mathematical declarations. A dependency marked `unprobed` had no separate public import test.

`Export.lean` reads both public and private environments from a client outside the module system. The comparison covers declaration kind, visibility, universe parameters, full types (including implicit and typeclass arguments, binder annotations and order), definition bodies, and constructor names and types for inductive types. It keeps constant references, numerals, levels and binder names, strips expression metadata and represents bound occurrences by de Bruijn indices. See `audit.py` for the encoding used to hash each layer. Proof terms are excluded from type equality and checked separately by builds and transitive axiom audits. The comparison follows dependencies within `LeanGeometry`, excluding unrelated `GMT.QValued` declarations. External libraries are tracked through pinned versions and constants referenced by expressions. This makes no claim of byte-for-byte identity across versions for the Lean kernel or every upstream definition.

## Changes to source files and direct imports

Relative to their respective baselines, both versions added the same 8 root imports and 28 `assert_no_sorry` checks. The file `test/LeanGeometryTests/IlmanenFlow.lean` is byte-identical. R51 added an independent axiom audit. Of the 145 Ilmanen modules added in R50, 129 remained unchanged. The other 16 changed as follows.

| Module | Changes in the port |
| --- | --- |
| `C1TangentGraphMetric` | Strict derivatives, nonnegative norms and scalar multiplication of measures |
| `CurvatureSliceZoomTransport`, `MaterialCurvatureRadonMeasure`, `ParabolicMeasure`, `ProperAnnularRadius` | Evaluation of scalar multiples of measures |
| `ImmersedChartAreaFormula` | Scalar multiplication of measures, closedness of finite-dimensional subspaces and comparison of infinite sums |
| `ImmersedTransverseOverlap` | Handling negation in a proof by contradiction |
| `LowDefectSurfaceSlice`, `MaterialFirstVariationTotalVariation` | Calls to the extended norm |
| `MaterialFiberCounting`, `MaterialProjectionAreaBudget` | Summability, disjointification and sums over countable unions |
| `ProperAnnularCurvature` | Public import routed through `ProperAnnularKernel` |
| `SeamArclengthDiameter`, `StationaryConeEquality` | Comparison of infinite sums, scalar multiplication and contraposition |
| `SurfaceVarifold`, `WeakShrinkerRadialMonotonicity` | Compactness instance inference and explicit type annotations |

R50 also edited two files for Theorem 3. R51 kept both original files from main and moved the two new **public** lemmas to `ProperAnnularKernel`. Their fully qualified names share the prefix `LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.RadialCoareaKernel`.

| Name | Defining module in R50 | Defining module in R51 and R52 |
| --- | --- | --- |
| `ae_regularBall_curvature_upper_bound` | `ProperLocalCurvatureEstimate` | `ProperAnnularKernel` |
| `weighted_curvatureEstimate` | `SharpMaterialRadialAbsorption` | `ProperAnnularKernel` |

### Results

* All 819 handwritten declarations correspond one-to-one by full name across R50, R51 and R52, including 4 baseline declarations in the two existing files. Of the other 815, 673 are public and 142 private. Tracking 173 further project dependencies gives 992 rows. Declaration kinds, privacy flags, universe parameters and constructor lists agree in all three versions.
* Of the 992 full types, 943 have identical raw expression hashes. Of 151 definition bodies, 148 are identical. From R50 to R51, 49 types and 3 definition bodies across 51 rows require explanation. From R51 to R52, all types and bodies in these 992 rows are identical. The R50/R51/R52 columns omit the module prefix `LeanGeometry.Ilmanen1995.` and retain full names for other modules. Hashes cover the type, body and metadata of each declaration and exclude module location. The final column shows `-` when the R50 and R51 hashes agree.
* The table below lists every kind of change between R50 and R51. The script exits with nonzero status on any other difference. Both Lean versions also ran the same [unfolding tests](../scripts/ilmanen_migration/Notation.lean) for the named set operations, symmetric difference and norms. Each test passed by `rfl`. The review found no added hypotheses or changes to geometric objects, quantifiers, constants or scope.
* Among the 28 acceptance declarations, the types of items 21–25 involve `inter`. Items 23 and 25 also involve `setMax`. Item 16 has the same type, with `inter`, `union` and `hygiene` in the body. The two other changed bodies belong to `S.projectionBaseOffSeamsAndSphere` and the dependency `LeanGeometry.Huisken1990.backwardGaussian`. The latter moved to `LeanGeometry.MeanCurvatureFlow.Gaussian` on main. The old Huisken module forwards the import and the mathematical formula is unchanged.

| Inventory label | Difference and check |
| --- | --- |
| `inter`, `union` | `Inter.inter` and `Set.instInter` became `Min.min` and `Set.instMin`. Likewise `Union.union` and `Set.instUnion` became `Max.max` and `Set.instMax`. In both versions membership reduces to conjunction and disjunction respectively. |
| `setMax` | The set supremum instance in `symmDiff` changed from a chain of projections from a complete atomic Boolean algebra to `Set.instMax`. The checks covered the entire instance chain, element type and levels. Both versions reduce to the union of two set differences. This also affects the private `sheetSide_error`. |
| `eNorm` | In `S.localFirstVariation_variation_le`, `ENorm.enorm` became `ENorm.eNorm`. On a normed group its value is still the nonnegative real norm embedded in the extended nonnegative reals. |
| `hygiene` | Macro-generated binder names differ in module or hygiene number. The rest of the structure must still match item by item, including name stems, binder kinds, parameter types and positions of occurrences. |
| `same`, `-` | The raw expression hashes agree or the item has no body to compare. A `+` joins multiple kinds of differences in a single expression. |

### Import visibility

In all three versions, the 676 public source declarations (including 3 from the baseline) passed `#check @fullName` after explicit import of the defining module. Importing only `LeanGeometry` made 634 available in every version, including all 28 acceptance items. The other 42 require more specific imports. They comprise 13 in `ParabolicCurvatureBallEnergy`, 9 in `FiniteSeamBallCover`, 7 in `MaterialCurvatureBallLIntegral`, 6 in `CurvatureSliceZoomTransport`, 3 in `AnnularTrackProper`, 2 in `RegularPlanarLevelNull`, 1 in `OpenSeamComplement` and 1 in `MaterialCylinderEnergy`. See the rows with `access = module`. These counts refer to tests on the historical commits.

Separate clients imported only `ProperLocalCurvatureEstimate` or only `SharpMaterialRadialAbsorption`. In R50 the first exposed both moved lemmas and the second exposed `weighted_curvatureEstimate`. In R51 and R52 neither old import exposes the moved lemmas. R50 clients using one of these modules alone need to add `import LeanGeometry.Ilmanen1995.ProperAnnularKernel` or use the root import. The root exposes both lemmas in R51 and R52. This change in direct import paths matters for compatibility.

## Mathematical scope of the 28 items

The order follows `#print axioms` in R51. The shared namespace `LeanGeometry.Ilmanen1995` is omitted, and `S` stands for `ProperImmersedSurfaceSlice`. The module line numbers in the inventory and the commands below locate the full binders and definitions. The reference is Tom Ilmanen, *Singularities of Mean Curvature Flow of Surfaces*, 1995 Preliminary Version.

### Theorem 1, pages 20–22

In flow entries 1 and 2 the material surface has a compatible countable atlas and the ambient space is a finite-dimensional real inner product space. The global inverse chart representative `p 0 0` already implies that the material surface is nonempty. The time domain contains [0,T) with T > 0. The inputs are joint C² regularity in charts, full spatial rank, velocity equal to mean curvature, properness of the track on each closed preterminal window, measurable representatives and Gram area in each chart. The initial area bound requires all centers and positive radii with constant Dπ. The printed +1 on page 21 conflicts with the slice selection window on page 22, so the proof uses −1.

| Number and name | Hypotheses and proved conclusions |
| --- | --- |
| 1 `IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker` | Given an area blow-up ν with weak convergence at every negative time, there exists a Radon weak shrinker W with mass ν(−1). Each ν(t) is its area dilation by √(−t). No genus bound is required. |
| 2 `exists_concentrating_slices_with_projection_covers_of_convergent_zoom` | Assume also smoothness of each slice and twice the capped genus ≤ G. For any prescribed sequence of positive scales tending to zero and its limits at each negative time, a single strictly increasing sequence of indices selects a subsequence giving W, τⱼ → −1, limits of both curvature measures, atom bounds and projection covers at small curvature. The selected slices are additionally scaled by 1/√(−τⱼ). |
| 14 `exists_quadratic_concentration_of_smooth_low_defect_slices` | Given a joint weak limit W and vanishing unit shrinker defect on every fixed ball, smooth slices, a genus bound and Cr² growth on all balls give convergence of both curvature measures on the same subsequence, a bound on the number of large atoms and small-ball control. |
| 15 `exists_weakShrinker_quadratic_concentration_of_smooth_low_defect_slices` | Under the same defect, smoothness, genus and growth conditions, extract a Radon weak shrinker and both curvature limits simultaneously without specifying W in advance. |
| 16 `HasSelectedGaussProjectionCovers` | Defines a finite family of orthonormal frames, a common small ball and eventual clipping and piecewise projection covers on each slice, allowing seams and multiple sheets. |
| 17 `exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices` | Assume C³ regularity in charts, convergence of the joint and curvature measures, an Ωr² bound on all balls, x in the mass support and Λ{x} < ε. For δ > 0, 0 < a < b and 2√(b² + 2δb) < 1, obtain item 16. |
| 18 `S.curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic` | For a smooth slice with twice the capped genus ≤ G and Cr² growth on origin-centered balls, the energy in the open ball of radius R > 0 at the origin is ≤ 4πG + 96C + 18CR² + the unit defect on the ball of triple radius. |
| 19 `S.curvatureEnergyMeasure_ball_le_radial_defect_add_quadratic` | Assume growth on all balls of the original slice. The actual parabolic rescaling at any center and positive scale satisfies the estimate of item 18. |

These conclusions leave open integral rectifiability of the limit, the full conformal branched immersion and a diffeomorphism away from the exceptional set.

### Theorem 4, equations (7), (8) and (11) on pages 5–6 and the direct proof on page 11

Let g be the finite value of twice the capped genus of the material surface divided by 2. For E, integrate |A|² over the material preimage of the open ball of radius r, integrate in time and divide by r². On a closed window, items 3, 4 and 8 require 0 < r, 0 ≤ t−r², initial area ≤ Dπq² at the same center for each q > 0, D ≥ 0 and finite genus. They yield time integrability, E ≤ 8πg + CD and, for each ε > 0, (1−ε)E ≤ 8πg + CD/ε with C = 16π exp(1) + 416π exp(1/4).

| Number and name | Hypotheses and proved conclusions |
| --- | --- |
| 3 `integral_curvature_of_smooth_proper_flow` | The flow is jointly smooth and spatially immersed on an open neighborhood of [0,t]. On the closed window the material velocity is H and the map from the entire window to the ambient space is proper. The material surface may be empty. |
| 4 `integral_curvature_of_compact_flow` | A compact material surface automatically gives properness on the whole window. The smoothness, immersion, velocity, area and genus conditions remain. |
| 5 `isProperMap_closed_flow_window_of_annular_meanCurvature` | For t > 0 assume properness on each slice and locally time-uniform control of H at each time on each closed annulus of unit thickness. The velocity equation gives properness on the entire window. |
| 6 `S.annular_curvatureEstimate` | A nonempty properly immersed slice is C³ in charts, squared distance has manifold smoothness of specified order n ≠ 0 and twice the capped genus of the material surface is ≤ G. The integral of \|A\|² in the unit ball is ≤ the integral of \|H\|² in the ball of twice the radius + 4πG + 24 times the area in that larger ball. |
| 7 `S.annular_curvatureEstimate_radius` | With smoothness of order n for the position map, the scaled version of item 6 holds for every positive r, with area coefficient 24/r². |
| 8 `exists_integral_curvature_cylinder_of_spacetime_proper_mcf` | The atlas interface has globally defined measurable representatives. Given joint C² regularity, smoothness on each slice, full rank, the velocity equation, proper tracks on every closed initial subinterval and the initial Gram area, construct a common area kernel and the actual curvature field and obtain the estimates above. |
| 9 `smoothFlowArea` | Takes the area of the material immersion in the given smooth domain and extends it by zero outside. |
| 10 `smoothFlowArea_spec` | Proves the Gram area formula in the native atlas at every time in the domain. |
| 11 `smoothFlowBallEnergy` | Defines the real integral of the squared norm of the material second fundamental form on the ball preimage with respect to item 9. The flow estimate proves integrability separately. |
| 12 `exists_nativeFlowCharts` | A nonempty surface, a smooth immersion on an open domain and the velocity equation on the closed window give a countable atlas, measurable inverse chart representatives, joint C² regularity, full rank and the velocity identity in charts. |
| 13 `contMDiff_nativeFlowSlice` | Restricting joint smoothness to each fixed time in the domain gives spatial smoothness. |

In these historical declarations, properness on each slice alone still does not suffice to apply item 3 directly. The closed time window also leaves out the version that requires no final slice.

### Theorem 2, pages 27–28

| Number and name | Hypotheses and proved conclusions |
| --- | --- |
| 20 `sheetSide` | Boolean true selects A, false its complement. If A is open, the complement includes the boundary. |
| 21 `exists_empty_sheetSide_inter_of_disjoint_frontiers` | In a preconnected U, suppose the two phase boundaries are disjoint, one connected and the other preconnected. Some choice of sides has empty intersection. |
| 22 `sheetSide_subset_of_null_inter` | Assume U open, B regular open and the measure positive on nonempty open sets. If the selected sides have null intersection, within U the interior of the first side lies in the interior of the opposite of the second side. |
| 23 `exists_null_sheetSide_inter_of_embedded_disk_limits` | Eventually along a nontrivial filter there are a continuous injection and two disjoint connected material sets whose images are exactly the two phase boundaries in U. If each phase converges in the preconnected U with symmetric difference tending to zero in measure, some pair of limiting sides has null intersection. No homeomorphism to a disk is assumed. |
| 24 `isLocalExtr_of_null_sheetSide_inter` | Assume nonempty open sets have positive measure, the selected sides have null intersection and local C¹ defining functions φ,ψ have nonzero dφ. A continuous parametrization X locally lying in the zero set of φ and touching at a zero of ψ gives a local extremum of ψ ∘ X. |
| 25 `tangent_eq_of_embedded_disk_limits` | Combine 23 and 24 in finite dimension and codimension one with dψ nonzero and X differentiable with injective derivative. The image of dX equals the kernel of dψ. |
| 26 `surfaceVarifoldFirstVariation_eq_half_drift_of_punctured` | Suppose W is locally finite with a quadratic mass bound on sufficiently small balls at q. The first variation identity with half drift for compactly supported C¹ test fields in the punctured domain then extends to all of U. |
| 27 `surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet` | A weak static shrinker V dominates the mass of W on small balls at q. Together with the punctured identity this gives the same extension. Domination is an input. |
| 28 `isWeakStaticSurfaceShrinker_of_punctured` | The test identity on the whole space minus one point and a quadratic mass bound on small balls give the weak static shrinker identity on the whole space. |

The table leaves open the derivation of the required material sheets, convergence of phase regions, domination and the punctured equation from the embedded flow in the paper, as well as classical graph regularity from the weak formulation. The R52 graph comparison also requires classical graphs as inputs.

## Reproduction and automated checks

Use Python 3.10 or later and a Git repository with R51 in its history. Start at the root of the repository containing these scripts. Set `R50`, `R51` and `R52` to absolute paths to three separate historical checkouts. First reconstruct R50 on C2 from the backup as above and pin the other two to the listed SHAs. Keep each checkout’s `lean-toolchain` and `lake-manifest.json`. Do not run `lake update`. After preparing dependencies and caches, run the following commands.

```sh
set -eu
P="$PWD/scripts/ilmanen_migration/audit.py"
OUT="$(mktemp -d)"
for root in "$R50" "$R51" "$R52"; do
  (
    cd "$root"
    git rev-parse HEAD
    lean --version
    if test -f scripts/check_dependency_lock.py; then
      python3 scripts/check_dependency_lock.py
    fi
    lake build --wfail
    lake test --wfail
    lake test
    lake env lean -DautoImplicit=false -DwarningAsError=true test/LeanGeometryTests/IlmanenFlow.lean
    audit=test/independent/IlmanenFlowAxioms.lean
    if test "$root" = "$R50"; then audit="$R51/$audit"; fi
    lake env lean -DwarningAsError=true "$audit"
    python3 "$P" --extract "$OUT"
  )
done
python3 "$P" "$OUT" > "$OUT/check.tsv"
cmp docs/ilmanen-migration.tsv "$OUT/check.tsv"
sha256sum "$OUT/check.tsv"
```

With only one source checkout, run `python3 "$P" --extract "$OUT"` in its build directory followed by `python3 "$P" "$OUT" --check-one 51`, replacing 51 with the actual round number. The script checks the source tree, declaration set, dependencies, locations, type and body fingerprints and root visibility. To inspect actual binders, run `lake env lean` in the corresponding checkout on a Lean file containing only `import LeanGeometry`, `set_option pp.explicit true`, `#check @fullName` and `#print fullName`. Explicitly import the defining module for declarations marked `module`.

Both test modes and public calls passed in all three versions. R50 used R51’s independent axiom client on 4.35.0. R51 and R52 used their own clients on 4.36.0. The third column counts individual `#print axioms` checks. The fourth counts project constants audited by the independent client, including private declarations.

| Snapshot | Strict build jobs | Explicit checks | Full audit (private) | Modules |
| --- | ---: | ---: | ---: | ---: |
| R50 | 4781 | 28 | 11562 (6310) | 723 |
| R51 | 13146 | 28 | 11526 (6278) | 724 |
| R52 | 13166 | 58 | 11658 (6366) | 733 |

In each version `sheetSide` has no axiom dependencies. The remaining explicit checks depend only on `propext`, `Classical.choice` and `Quot.sound`. The full transitive audit gives the same union. Project constant totals include compiler-generated items, so differences in counts do not establish changes in handwritten declarations. The reproduced table has SHA-256 `da2b221bc1e7e8015d1d9bdf3ae8406defa4afef8c3b3d7d0518d56d6dce6764`.

### Compatibility check after R52

This check is separate from the three-version inventory. It tests the current checkout only for compatibility with existing public constants in R52. After extracting `52.jsonl` above, run the following from the current repository root.

```sh
export OUT
ILMANEN_DUMP="$OUT/current.jsonl" lake env lean -DwarningAsError=true scripts/ilmanen_migration/Export.lean
PYTHONPATH=scripts/ilmanen_migration python3 -B - <<'PY'
from pathlib import Path
from audit import Dump
import os

base = Path(os.environ["OUT"])
r52 = Dump(base / "52.jsonl")
now = Dump(base / "current.jsonl")
def exported(d):
    return {name: d.fingerprint(name) for name, decl in d.decls.items()
            if decl.module.startswith("LeanGeometry.Ilmanen1995.") and not decl.private}

old, new = exported(r52), exported(now)
assert len(old) == 5256
assert old.items() <= new.items()
print(len(old), len(new), sorted(new.keys() - old.keys()))
PY
NAMES="$OUT/names52.txt" VISIBLE="$OUT/current.txt" lake env lean -DwarningAsError=true "$OUT/LeanGeometry52.lean"
cmp "$OUT/LeanGeometry52.txt" "$OUT/current.txt"
lake env lean -DautoImplicit=false -DwarningAsError=true "$OUT/root52.lean"
```

This count covers nonprivate constants in all imported `LeanGeometry.Ilmanen1995` modules, including generated items. The inventory above tracks only source declarations involved in the R50 migration. The final three lines also test whether the R50 public names remain visible and callable under both the R52 and current root imports.
