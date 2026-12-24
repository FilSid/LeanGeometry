module

import LeanGeometry.GMT.QValued.DLSComplexPlanarBall
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedPlanarBall
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n Q : ℕ} [NeZero n] {F g : Source 2 → Sym (Source n) Q}
    {c : Source 2} {r d D : ℝ} (hQ : 0 < Q)
    (hm : IsDirMinimizing ⟨ball c r,isOpen_ball⟩ F) (hf : HasDirichletEnergy (ball c r) F d)
    (ht : HasSobolevTrace ⟨ball c r,isOpen_ball⟩ F g)
    (hg : HasPlanarBoundaryEnergy c r g D) : d ≤ Q * r * D :=
  dls_proposition_3_10_planar hQ hm hf ht hg

end

assert_no_sorry LeanGeometry.QValued.dlsZoom
assert_no_sorry LeanGeometry.QValued.dlsZoom_apply
assert_no_sorry LeanGeometry.QValued.dlsZoom_symm
assert_no_sorry LeanGeometry.QValued.dlsZoom_dist
assert_no_sorry LeanGeometry.QValued.dlsZoom_preimage_ball
assert_no_sorry LeanGeometry.QValued.dlsZoom_preimage_unit
assert_no_sorry LeanGeometry.QValued.dlsZoom_measure
assert_no_sorry LeanGeometry.QValued.dlsZoom_quasiMeasurePreserving
assert_no_sorry LeanGeometry.QValued.dlsZoom_integral
assert_no_sorry LeanGeometry.QValued.dlsZoom_memLp
assert_no_sorry LeanGeometry.QValued.IsWeakPartial.zoom
assert_no_sorry LeanGeometry.QValued.IsSobolevBound.zoom
assert_no_sorry LeanGeometry.QValued.IsLeastSobolevBound.zoom
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.zoom
assert_no_sorry LeanGeometry.QValued.HasDirichletEnergy.zoom_disk
assert_no_sorry LeanGeometry.QValued.dlsZoom_average
assert_no_sorry LeanGeometry.QValued.dlsZoom_symm_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsZoom_boundary_ae
assert_no_sorry LeanGeometry.QValued.dlsZoom_ball_average
assert_no_sorry LeanGeometry.QValued.HasSobolevTrace.zoom_disk
assert_no_sorry LeanGeometry.QValued.HasPlanarBoundaryEnergy
assert_no_sorry LeanGeometry.QValued.hasPlanarBoundaryEnergy_iff
assert_no_sorry LeanGeometry.QValued.dls_proposition_3_10_planar

end LeanGeometryTests.QValuedPlanarBall
