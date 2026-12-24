module

import LeanGeometry.GMT.QValued.DLSComplexSlicingEnergy
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSlicingEnergy
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {n Q : ℕ} [NeZero n] [NeZero Q] {c : Source 2} {R : ℝ}
    {f : Source 2 → Sym (Source n) Q} {a : Source 2 → Fin Q → Source n}
    {L : Source 2 → Fin Q → Source 2 →L[ℝ] Source n}
    (hf : MemMetricSobolev (ball c R) 2 f)
    (hd : ∀ᵐ x ∂volume.restrict (ball c R), HasApproxQFDerivAt f (a x) (L x) x) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ b : Source 2 → Sym (Source n) Q,
      HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f b ∧
      HasPlanarBoundaryEnergy c r b (dlsTangentialEnergy c r L) :=
  dls_ae_planar_boundary_energy hf hd

end

assert_no_sorry LeanGeometry.QValued.dls_planar_approximation
assert_no_sorry LeanGeometry.QValued.dls_memLp_angles
assert_no_sorry LeanGeometry.QValued.dlsUnitTangent
assert_no_sorry LeanGeometry.QValued.dlsUnitTangent_norm
assert_no_sorry LeanGeometry.QValued.dlsUnitTangent_continuous
assert_no_sorry LeanGeometry.QValued.dlsCirclePoint_deriv
assert_no_sorry LeanGeometry.QValued.dls_scalar_circle_restriction
assert_no_sorry LeanGeometry.QValued.dlsPlaneJet
assert_no_sorry LeanGeometry.QValued.dlsPlaneJet_apply
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.circle_restriction
assert_no_sorry LeanGeometry.QValued.dls_hasCircleEnergy_of_white
assert_no_sorry LeanGeometry.QValued.dls_circle_lift_white
assert_no_sorry LeanGeometry.QValued.DLSVectorGradient.eq_on_eq
assert_no_sorry LeanGeometry.QValued.dls_plane_jet_speed
assert_no_sorry LeanGeometry.QValued.dls_unit_frame_energy
assert_no_sorry LeanGeometry.QValued.dls_tangential_energy
assert_no_sorry LeanGeometry.QValued.dls_ae_planar_boundary_energy

end LeanGeometryTests.QValuedSlicingEnergy
