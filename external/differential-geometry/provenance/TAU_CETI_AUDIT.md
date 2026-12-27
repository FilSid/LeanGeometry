# Qin v1.0.0 and Tau Ceti compatibility review

2026-12-26. The source pins are [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
Both use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The trial used separate source trees and Lake environments, explicit
targets, `autoImplicit = false` and `maxSynthPendingDepth = 3`. It reused
the pinned Mathlib and Tau Ceti object files read-only and compiled
missing official modules in a separate scratch area. No umbrella target
was built. This is an isolated experiment. Publication requires a clean
replay of the selected revision and normal contribution checks.

## Selected adaptations

Seven files changed in this trial. All retain their original paths. All nine files under
`DifferentialGeometry/External/TauCeti/` and both moved paths remain
accounted for. The project keeps the original notices, source maps and
modification histories. See the package modification log for the local adaptation.

| Path relative to External/TauCeti | Decision and evidence |
| --- | --- |
| `Analysis/Calculus/Sard/EqualDimension` | Preserve `MeasureTheory.addHaar_image_eq_zero_of_not_surjective_fderivWithin` and its weaker assumptions. Install the domain Borel structure inside the proof and call the official theorem. A proof-only import preserves the old public imports. A public import selected the stronger `TauCeti` version inside Morse and required an unwanted domain measurable space. The corrected version compiled with both Sard and Morse clients. |
| `Analysis/Calculus/Morse/Generic` | Retain the three derivative-bijectivity statements. The official file expresses nondegeneracy of critical points. The Qin client uses its original perturbation interface. |
| `Geometry/Manifold/LocallyFlat/Smooth` | Retain the three immersion and slice-chart results. Qin's statements about an immersion at a point with a complement and an inducing map differ from the official embedding interface. SliceChart and LocalSeparation compiled. |
| `Analysis/ODE/Regularity` | Retain the name and statement for ordinary derivatives over real open sets. Use `IsOpen.uniqueDiffOn` and `HasDerivAt.hasDerivWithinAt` to apply the official theorem. |
| `Analysis/ODE/UniformTime` | Preserve the old `ODE` statement. Obtain the uniform radius and time window from `ContDiffAt` before specializing at the requested initial time. |
| `Geometry/Manifold/MFDeriv/Curve` | Re-export the official module. Keep three aliases with their full old names inside `TauCeti.Manifold` for the `ContMDiffOn` and `ContMDiff` theorems moved into the root namespace. No extra velocity definitions are needed. |
| `Geometry/Manifold/IntegralCurve/Basic` | Reuse official Basic and Regularity. Keep the original extended-chart derivative name via `HasMFDerivAt.hasDerivAt_extChartAt_comp` and the original names for the three regularity theorems. The original exported data also includes a generated proof helper. |
| `Geometry/Manifold/IntegralCurve/Extension` | Re-export official Extension and the Qin adapters. All seven original declarations retain their types and axiom sets. |
| `Geometry/Manifold/IntegralCurve/Maximal` | Retain the original for the unverified archive chain. The official file changes ten of the 23 old signatures, including the interval membership argument of `maximalIntegralCurve_zero`, upper and lower endpoint bounds and escape lemmas. It is unsafe to import both providers in one environment. |

The relocated `Geometry/Manifold/IntegralCurve/Flow` and
`Geometry/Manifold/IntegralCurve/SmoothDependence` belong to the same
unverified archive chain. Keep the original implementations together
with Maximal until the affected consumers pass. Exclude the three
modules from default imports. A standalone trial with the official
versions passed Suspension, CompactSupportFlow, ExitTime, BoundedFlow
and MaximalSolution after changes to their callers. Public membership
lemmas replace reduction through the official flow-domain definition.
The official local and global smoothness statements assume completeness.
The finite-dimensional Qin setting supplies it via
`FiniteDimensional.completeSpace ℝ E`. These isolated successes do
not establish the complete geodesic, exponential and variation chains.

The seventh changed file is `Topology/Simplex/Coordinates.lean`. It
preserves both finite-index proofs with the names
`qinContractibleSpaceOfFinite` and
`qinLocallyPathConnectedSpaceOfFinite` at priority 900. Official Tau Ceti
keeps priority for finite, nonempty infinite and empty-index cases where
applicable. The empty case checks local path connectedness. No
contractibility of the empty simplex is assumed.

## Provider boundary

The supported entries have no path to Qin's archival
`Geometry.Connection.Trivial` or the eleven Tau-derived files. The
official Tau Ceti module provides `CovariantDerivative.trivial` and
`trivial_apply`. Keep the priority-900 `trivial_contMDiff` proof and
the earlier Qin attribution in `LeanGeometry.Imports.Bundles`. The
official real instance requires a real twice differentiable manifold.
The existing fallback works over any nontrivially normed field with
a once differentiable manifold.

Qin's archival Trivial module is incompatible with importing both
providers unchanged. A separate experiment replaced it by a public
import of the official module. Both import orders in ordinary and
module clients passed the provider and instance probes with the
original Bundles. A scan found 150 old positional calls in 53 files,
including the definition file itself. The old applications pass the
model and manifold explicitly while the official version takes them as
implicit arguments. Keep that untested archive outside the supported
graph until the affected applications have been replayed. Reject new
entries at the support-list gate until checked. Do not mix duplicate
providers.

## API evidence

Two independent compilations exercised the original and adapted nine
External/TauCeti files. A module-filtered copy of the public interface
exporter recovered all 94 original public names after adaptation.
The exported kinds, universe parameters, type expressions and transitive
axiom sets agreed. The comparison normalizes only hygiene suffixes on
compiler-generated binder names, which include the module path. Of
the 94 names, 54 now have official providers and 40 still have Qin
providers. No dependency outside `propext`, `Classical.choice` and
`Quot.sound` was found. The check compares exported signatures and
axioms. It does not prove equality of definition bodies, transparency
or all transitive client behavior.

Seven negative controls rejected a missing name, missing provider,
duplicate declaration, changed binder, additional axiom, removed
axiom and truncated export. These controls mutate exported data in a
temporary directory. They do not edit source files.

## Per-declaration results

The evidence covers the nine modules named below, with 94 rows. Each
heading gives the origin under `DifferentialGeometry.External.TauCeti`.
**Qin** means that the declaration still comes from that module.
**Official** means the corresponding module under `TauCeti`, with the
same suffix as the heading. Each row uses the original fully qualified
declaration name. **Match** means the name, exported kind, universe
parameters, binder annotations, normalized type and transitive axiom set
agree. Every row on both sides has exactly `propext`, `Classical.choice`
and `Quot.sound` in the transitive set. The generated helper
`IsMIntegralCurve.contMDiff_succ._proof_1` is included in the count.

The module-level compiler export hides bodies. In particular, Lean's
public interface can represent hidden implementations as axiom-shaped
entries. The dependency check uses the separate exported transitive
axiom arrays for each name. This record does not infer trust from
declaration names or the absence of visible bodies.

### `Geometry.Manifold.MFDeriv.Curve`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 1 | `MDifferentiableAt.curveVelocity_comp_mfderiv` | Official | Match |
| 2 | `TauCeti.Manifold.ContMDiff.continuous_curveVelocityLift` | Qin | Match |
| 3 | `TauCeti.Manifold.ContMDiffOn.continuousOn_curveVelocityLift` | Qin | Match |
| 4 | `TauCeti.Manifold.ContMDiffOn.continuousOn_curveVelocityLiftWithin` | Qin | Match |
| 5 | `TauCeti.Manifold.curveVelocity` | Official | Match |
| 6 | `TauCeti.Manifold.curveVelocityLift` | Official | Match |
| 7 | `TauCeti.Manifold.curveVelocityLiftWithin` | Official | Match |
| 8 | `TauCeti.Manifold.curveVelocityLiftWithin_apply` | Official | Match |
| 9 | `TauCeti.Manifold.curveVelocityLiftWithin_proj` | Official | Match |
| 10 | `TauCeti.Manifold.curveVelocityLiftWithin_snd` | Official | Match |
| 11 | `TauCeti.Manifold.curveVelocityLiftWithin_univ` | Official | Match |
| 12 | `TauCeti.Manifold.curveVelocityLift_apply` | Official | Match |
| 13 | `TauCeti.Manifold.curveVelocityLift_proj` | Official | Match |
| 14 | `TauCeti.Manifold.curveVelocityLift_snd` | Official | Match |
| 15 | `TauCeti.Manifold.curveVelocityWithin` | Official | Match |
| 16 | `TauCeti.Manifold.curveVelocityWithin_apply` | Official | Match |
| 17 | `TauCeti.Manifold.curveVelocityWithin_comp` | Official | Match |
| 18 | `TauCeti.Manifold.curveVelocityWithin_const` | Official | Match |
| 19 | `TauCeti.Manifold.curveVelocityWithin_eq_derivWithin` | Official | Match |
| 20 | `TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt` | Official | Match |
| 21 | `TauCeti.Manifold.curveVelocityWithin_map` | Official | Match |
| 22 | `TauCeti.Manifold.curveVelocityWithin_of_mem_nhds` | Official | Match |
| 23 | `TauCeti.Manifold.curveVelocityWithin_subset` | Official | Match |
| 24 | `TauCeti.Manifold.curveVelocityWithin_univ` | Official | Match |
| 25 | `TauCeti.Manifold.curveVelocity_apply` | Official | Match |
| 26 | `TauCeti.Manifold.curveVelocity_comp` | Official | Match |
| 27 | `TauCeti.Manifold.curveVelocity_const` | Official | Match |
| 28 | `TauCeti.Manifold.curveVelocity_eq_deriv` | Official | Match |
| 29 | `TauCeti.Manifold.curveVelocity_eq_mfderiv_fst` | Official | Match |
| 30 | `TauCeti.Manifold.curveVelocity_eq_mfderiv_snd` | Official | Match |
| 31 | `TauCeti.Manifold.derivWithin_extChartAt_comp_curve` | Official | Match |
| 32 | `TauCeti.Manifold.hasDerivAt_comp_curve` | Official | Match |
| 33 | `TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve` | Official | Match |
| 34 | `TauCeti.Manifold.hasDerivWithinAt_comp_curve` | Official | Match |
| 35 | `TauCeti.Manifold.hasDerivWithinAt_extChartAt_comp_curve` | Official | Match |
| 36 | `TauCeti.Manifold.hasMFDerivAt_curveVelocity` | Official | Match |
| 37 | `TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin` | Official | Match |
| 38 | `TauCeti.Manifold.tangentMapWithin_unit_eq_curveVelocityLiftWithin` | Official | Match |
| 39 | `TauCeti.Manifold.tangentMap_curveVelocityLift` | Official | Match |
| 40 | `TauCeti.Manifold.tangentMap_curveVelocityLiftWithin` | Official | Match |
| 41 | `TauCeti.Manifold.variationField` | Official | Match |
| 42 | `TauCeti.Manifold.variationField_apply` | Official | Match |
| 43 | `TauCeti.Manifold.variationField_def` | Official | Match |
| 44 | `TauCeti.Manifold.variationField_eq_mfderiv` | Official | Match |
| 45 | `TauCeti.Manifold.variationField_eq_zero` | Official | Match |

### `Geometry.Manifold.IntegralCurve.Basic`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 46 | `IsMIntegralCurve.contMDiff` | Qin | Match |
| 47 | `IsMIntegralCurve.contMDiff_succ` | Qin | Match |
| 48 | `IsMIntegralCurve.contMDiff_succ._proof_1` | Qin | Match |
| 49 | `IsMIntegralCurveAt.contMDiffAt_two` | Qin | Match |
| 50 | `IsMIntegralCurveAt.map_of_mfderiv_eq` | Official | Match |
| 51 | `IsMIntegralCurveAt.of_extChartAt_symm` | Official | Match |
| 52 | `IsMIntegralCurveOn.congr` | Official | Match |
| 53 | `IsMIntegralCurveOn.eqOn_of_contDiffOn_extChartAt` | Official | Match |
| 54 | `IsMIntegralCurveOn.hasDerivAt_extChartAt` | Qin | Match |
| 55 | `IsMIntegralCurveOn.map_of_mfderiv_eq` | Official | Match |

### `Analysis.ODE.Regularity`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 56 | `TauCeti.contDiffOn_succ_of_hasDerivAt_comp` | Qin | Match |

### `Analysis.ODE.UniformTime`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 57 | `ODE.exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem` | Qin | Match |

### `Geometry.Manifold.IntegralCurve.Extension`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 58 | `IsMIntegralCurveOn.eventually_notMem_nhdsGT` | Official | Match |
| 59 | `IsMIntegralCurveOn.eventually_notMem_nhdsLT` | Official | Match |
| 60 | `IsMIntegralCurveOn.exists_gt_isMIntegralCurveOn_Ioo` | Official | Match |
| 61 | `IsMIntegralCurveOn.exists_gt_isMIntegralCurveOn_Ioo_of_tendsto` | Official | Match |
| 62 | `IsMIntegralCurveOn.exists_lt_isMIntegralCurveOn_Ioo` | Official | Match |
| 63 | `IsMIntegralCurveOn.exists_lt_isMIntegralCurveOn_Ioo_of_tendsto` | Official | Match |
| 64 | `exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo` | Official | Match |

### `Geometry.Manifold.IntegralCurve.Maximal`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 65 | `IsMIntegralCurveOn.eqOn_maximalIntegralCurve` | Qin | Match |
| 66 | `IsMIntegralCurveOn.subset_maximalIntegralCurveInterval` | Qin | Match |
| 67 | `TauCeti.eventually_mem_maximalIntegralCurveInterval` | Qin | Match |
| 68 | `eventually_notMem_nhdsGT_maximalIntegralCurve` | Qin | Match |
| 69 | `eventually_notMem_nhdsLT_maximalIntegralCurve` | Qin | Match |
| 70 | `exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB` | Qin | Match |
| 71 | `exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB` | Qin | Match |
| 72 | `exists_isMIntegralCurveOn_maximalIntegralCurve_eq` | Qin | Match |
| 73 | `isMIntegralCurveOn_maximalIntegralCurve` | Qin | Match |
| 74 | `isMIntegralCurve_maximalIntegralCurve` | Qin | Match |
| 75 | `isOpen_maximalIntegralCurveInterval` | Qin | Match |
| 76 | `isPreconnected_maximalIntegralCurveInterval` | Qin | Match |
| 77 | `maximalIntegralCurve` | Qin | Match |
| 78 | `maximalIntegralCurveInterval` | Qin | Match |
| 79 | `maximalIntegralCurveInterval_eq_univ_iff` | Qin | Match |
| 80 | `maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo` | Qin | Match |
| 81 | `maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow` | Qin | Match |
| 82 | `maximalIntegralCurve_eq_of_not_mem` | Qin | Match |
| 83 | `maximalIntegralCurve_zero` | Qin | Match |
| 84 | `not_mapClusterPt_nhdsGT_maximalIntegralCurve` | Qin | Match |
| 85 | `not_mapClusterPt_nhdsLT_maximalIntegralCurve` | Qin | Match |
| 86 | `ordConnected_maximalIntegralCurveInterval` | Qin | Match |
| 87 | `zero_mem_maximalIntegralCurveInterval` | Qin | Match |

### `Analysis.Calculus.Sard.EqualDimension`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 88 | `MeasureTheory.addHaar_image_eq_zero_of_not_surjective_fderivWithin` | Qin | Match |

### `Analysis.Calculus.Morse.Generic`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 89 | `TauCeti.ae_forall_bijective_fderiv_fderiv_sub` | Qin | Match |
| 90 | `TauCeti.dense_forall_bijective_fderiv_fderiv_sub` | Qin | Match |
| 91 | `TauCeti.exists_norm_lt_forall_bijective_fderiv_fderiv_sub` | Qin | Match |

### `Geometry.Manifold.LocallyFlat.Smooth`

| # | Original declaration | New provider | Result |
| ---: | --- | --- | --- |
| 92 | `Manifold.IsImmersionAtOfComplement.contMDiffOn_equiv_symm_extend_codChart` | Qin | Match |
| 93 | `Manifold.IsImmersionAtOfComplement.equiv_symm_extend_codChart_apply` | Qin | Match |
| 94 | `Manifold.IsImmersionAtOfComplement.exists_contMDiffOn_slice_chart` | Qin | Match |

## Reproduction

1. Use separate Lake projects for the pristine Qin revision and the
   adapted package. Keep the toolchain and Mathlib pin fixed. Give the
   adapted package an explicit dependency on the official Tau Ceti pin.
2. Compile each of the nine named modules in both projects. In the
   adapted project also compile the official MFDeriv.Curve,
   IntegralCurve.Basic and IntegralCurve.Extension providers. Use exact
   entries without either umbrella. Keep the two project environments
   separate and let Lake configure the search paths.
3. Run the LeanGeometry public interface exporter in each project with
   these explicit roots. Filter the resulting per-module records to the
   specified providers. Compare every original full name across the
   combined candidate records. Resolve expression DAG references within
   each module before comparing. Keep binder kinds, named arguments and
   all universe data. For a generated hygienic binder such as an instance
   argument, remove only the module-specific hygiene suffix starting at
   `._@.` when the `._hygCtx.` marker occurs.
4. Compare the sorted transitive axiom lists independently for every row.
   The separate acceptance suite still applies to each supported entry.

### Local source fingerprints

These are SHA-256 digests of the seven trial files relative to
`DifferentialGeometry/`. Recheck the revision if any byte changes.

| Path | SHA-256 |
| --- | --- |
| `External/TauCeti/Analysis/Calculus/Sard/EqualDimension.lean` | `f989cadb2d3cfe6638929feacf08d174606eeaa16f4615ac9742bdddbc736627` |
| `External/TauCeti/Analysis/ODE/Regularity.lean` | `dfe73a1e513231e01dd2302c4ac7ab92ea60a2f19ddc68b2e3441e35a22345c9` |
| `External/TauCeti/Analysis/ODE/UniformTime.lean` | `d7b3d38ad81542669194166f52eb2d68293b5f148c26fdb603596e18683be4a3` |
| `External/TauCeti/Geometry/Manifold/IntegralCurve/Basic.lean` | `e40f6a80fe056d8e7e0cf0fa24b384a370fda944f9b6fa6f7b650a10564b790e` |
| `External/TauCeti/Geometry/Manifold/IntegralCurve/Extension.lean` | `df9636c68fc167f66a5e66c124263b510f460f9c5c173577ba84ae645b78324c` |
| `External/TauCeti/Geometry/Manifold/MFDeriv/Curve.lean` | `7de520fc1579e2c5538834e60e25b887333143ec4a2531e4bda37d0ed3fa00b2` |
| `Topology/Simplex/Coordinates.lean` | `a39321b9f8a75aef3168af8330132eb92d26c153b97a53405690d562642b1d11` |

## Additional isolated checks of the retained sources

The five candidate patches were reapplied to the original Git blobs and
all seven resulting file hashes matched this trial. A single Lake
environment then loaded all eleven Qin modules, including both relocated
files. The 94 entries compared above remained unchanged in this joint
import. The two relocated files were kept byte-for-byte from Qin v1.0.0.
They compiled from source with the six adapters and the original
Maximal. The Flow closure contained 41 Qin modules and the SmoothDependence
closure contained 40. Each count includes its starting module. Their
original closures had 43 and 42 respectively. IntegralCurve.Basic now
uses the official regularity and velocity providers, so two earlier
Qin imports leave the closure.

The ten additional exported entries listed below were checked for
provider and transitive axioms in the joint environment. All ten use
exactly `propext`, `Classical.choice` and `Quot.sound`. Two are generated
simplification helpers. This check is separate from the original
94-name comparison.

| Provider under `DifferentialGeometry.Geometry.Manifold.IntegralCurve` | Fully qualified name |
| --- | --- |
| Flow | `TauCeti.contMDiffOn_maximalIntegralCurve` |
| Flow | `TauCeti.isOpen_maximalIntegralCurveFlowDomain` |
| Flow | `TauCeti.maximalIntegralCurveFlowDomain` |
| Flow | `TauCeti.maximalIntegralCurveInterval_maximalIntegralCurve_eq_preimage` |
| Flow | `TauCeti.maximalIntegralCurve_add` |
| Flow | `TauCeti.mem_maximalIntegralCurveFlowDomain` |
| Flow | `TauCeti.mem_maximalIntegralCurveFlowDomain._simp_1` |
| Flow | `TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff` |
| Flow | `TauCeti.mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff._simp_1` |
| SmoothDependence | `TauCeti.contMDiffAt_maximalIntegralCurve` |

Four clients exercised the selected provider boundary with both import
orders and both Lean import modes. They loaded Qin simplex coordinates,
the official simplex and trivial-connection modules, and the existing
`LeanGeometry.Imports.Bundles`. Each passed with warnings treated as
errors. In each case Lean selected the official finite-index and
empty-index instances and the real trivial-connection regularity
instance. The fallback proved the general-field case. Importing the
unchanged Qin archival Trivial module together with the official
provider was separately rejected by Lean for the duplicate
`CovariantDerivative.trivial` declaration.

For the proposed future switch, a structural comparison of the official
Maximal signatures identified nine removals of an assumption that zero
belongs to the maximal interval. The remaining changed statement,
`isMIntegralCurve_maximalIntegralCurve`, drops `[CompleteSpace E]`.
Removing only those unused binders and adjusting the de Bruijn indices
recovered each new signature. Eight isolated Lean examples also tested
the official flow law, initial value, domain membership, time translation
and the smoothness results in the original finite-dimensional setting.
They passed with warnings treated as errors. These tests do not cover
every consumer of the old explicit argument or of definitional unfolding.

## Additional archive evidence

The eleven-module comparison was repeated against the original Qin
v1.0.0 sources. **All 104 original entries** matched on kind, universe
parameters, type and transitive axioms. The ten entries from Flow and
SmoothDependence also retained their providers. These two files were
compiled against both versions of their dependencies. The trial reused
35 Qin modules after checking identical sources, identical compiler
settings and no dependency on a changed module.

The selected adapters passed a 90-module Qin build covering 21 targets
without warnings. These were the eleven Tau-derived files, simplex
coordinates, the isolated archival Trivial, Morse.Generic, Sard,
SliceChart, LocalSeparation, CompactSupportFlow, MaximalSolution,
BoundedFlow and ExitTime. Two additional original callers passed with
warnings treated as errors. All their Qin dependencies except the
selected adapters matched v1.0.0 byte for byte.

| Caller under `DifferentialGeometry` | Adapter | Qin closure |
| --- | --- | ---: |
| `Analysis.Calculus.Variation.ClockReparametrization` | MFDeriv.Curve | 160 |
| `Geometry.Comparison.Volume.BoundaryGeodesicRegularity` | ODE.Regularity | 112 |

A direct import of the official curve module failed at
`TauCeti.Manifold.ContMDiff.continuous_curveVelocityLift`. The selected
alias let the original caller compile unchanged. An independent trial
also passed after adapting the caller to the root namespace.

### Limits of the flow experiment

Lean's header parser counted **1,517** distinct Qin modules across
Metric.Basic, Trivial, Coordinates, Suspension, ExitTime,
CompactSupportFlow, BoundedFlow, MaximalSolution, the two callers above
and the five remaining targets below. The original and selected trees
have the same union. The exploratory switch to official flow providers
would reduce it to 1,508. Counts include each starting module and
overlap. The five large chains were stopped during dependency builds.
None is certified.

| Unfinished target under `DifferentialGeometry` | Original | Selected | Exploratory |
| --- | ---: | ---: | ---: |
| `Geometry.Geodesic.Flow.FiniteMetric` | 1,111 | 1,110 | 1,102 |
| `Geometry.Exponential.FiniteMetric` | 1,112 | 1,111 | 1,103 |
| `Geometry.Geodesic.FiniteMetric.Homogeneity` | 1,113 | 1,112 | 1,104 |
| `Geometry.Comparison.FiniteSoul.SoulCarrierFlow` | 1,497 | 1,496 | 1,488 |
| `Geometry.Comparison.Soul.NormalFlowOpenCore` | 1,489 | 1,488 | 1,480 |

Separate Lean tests quantified over a tangent-bundle vector field with
the spray's regularity and zero-section hypotheses. Both providers
passed the flow and exponential-map proofs, with warnings treated as
errors and seven `assert_no_sorry` checks each. This isolates the API
calls. It leaves the concrete metric spray, chart proofs and full
transitive imports unverified. Keep the original Maximal, Flow and
SmoothDependence outside supported imports.

### Additional graph conflicts

A lexical screen of explicit declarations and namespaces flagged 130
potential name matches. It can miss generated names and anonymous
instances. Lean parsed the library, tests, starter, ten OpenGA modules,
48 PaperLib modules, 21 elliptic modules and 120 supported Qin modules.
The resulting 239 direct Tau Ceti imports reached 1,453 Tau Ceti modules.
None of the 130 pairs had both sources selected.

Four matching names involved supported Schoenflies modules. Their
counterparts under `TauCeti.Combinatorics.Graph` were unreachable.
Lean rejected both import orders for each pair after compiling the
individual sources with their respective package settings.

| Schoenflies.Graph | Tau Ceti graph module | First duplicate | Other shared name |
| --- | --- | --- | --- |
| Walk | Connectivity.Component | `Graph.Connected` | `Graph.Connected.nonempty` |
| Degree | Incidence.Basic | `Graph.finite_incidenceSet` | `Graph.finite_loopSet` |

The pairs use different definitions of connectivity or different
finiteness assumptions. Recheck joint imports before expanding the
supported scope on either side.
