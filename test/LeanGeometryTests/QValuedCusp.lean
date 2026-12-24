module

import LeanGeometry.GMT.QValued.DLSPoincareCounterexample
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedCusp
open LeanGeometry.QValued MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal Manifold Bundle TauCeti
attribute [local instance] dls_flat_continuous

example : MemMetricSobolev DLSCusp.domain 1 DLSCusp.map := DLSCusp.euclidean_sobolev
example (T : Sym (Source 1) 1) :
    ¬ MemLp (fun z => matchingDist (DLSCusp.map z) T) 2
      (volume.restrict (DLSCusp.domain : Set (Source 2))) := DLSCusp.no_center T

example : ∃ V : Opens (Source 2),
      IsOpen (univ : Set V) ∧ IsConnected (univ : Set V) ∧
      IsDLSRiemannianLipschitzDomain 1 (univ : Set V) ∧ ¬ IsCompact (closure (univ : Set V)) ∧
      (∃ R : ℝ≥0∞, R ≠ ∞ ∧ ∀ x y : V, _root_.Manifold.riemannianEDist 𝓘(ℝ, Source 2) x y ≤ R) ∧
      ∃ f : V → Sym (Source 1) 1,
        MemDLSRiemannianSobolev dlsFlatFrame univ 1 f ∧
        ∀ T, ¬ MemLp (fun x => matchingDist (f x) T) (dlsSobolevExponent 2 1)
          (riemannianVolume 𝓘(ℝ, Source 2) V) :=
  dls_poincare_bounded_counterexample
assert_no_sorry LeanGeometry.QValued.DLSCusp.domain
assert_no_sorry LeanGeometry.QValued.DLSCusp.center
assert_no_sorry LeanGeometry.QValued.DLSCusp.center_mem
assert_no_sorry LeanGeometry.QValued.DLSCusp.star
assert_no_sorry LeanGeometry.QValued.DLSCusp.connected
assert_no_sorry LeanGeometry.QValued.DLSCusp.bounded
assert_no_sorry LeanGeometry.QValued.DLSCusp.value
assert_no_sorry LeanGeometry.QValued.DLSCusp.value_integrable
assert_no_sorry LeanGeometry.QValued.DLSCusp.cube_integrable
assert_no_sorry LeanGeometry.QValued.DLSCusp.value_not_memLp
assert_no_sorry LeanGeometry.QValued.DLSCusp.map
assert_no_sorry LeanGeometry.QValued.DLSCusp.euclidean_sobolev
assert_no_sorry LeanGeometry.QValued.DLSCusp.no_center
assert_no_sorry LeanGeometry.QValued.DLSCusp.finite_diameter
assert_no_sorry LeanGeometry.QValued.dlsFlatFrame
assert_no_sorry LeanGeometry.QValued.dls_flat_continuous
assert_no_sorry LeanGeometry.QValued.dls_flat_volume
assert_no_sorry LeanGeometry.QValued.dls_flat_chartVector
assert_no_sorry LeanGeometry.QValued.dls_flat_memLp_iff
assert_no_sorry LeanGeometry.QValued.MemMetricSobolev.flatManifold
assert_no_sorry LeanGeometry.QValued.dls_poincare_bounded_counterexample

end LeanGeometryTests.QValuedCusp
