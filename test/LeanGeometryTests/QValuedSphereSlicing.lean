module

import LeanGeometry.GMT.QValued.DLSSliceProbeGradient
import LeanGeometry.GMT.QValued.DLSSphereSlicing
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSphereSlicing
open LeanGeometry.QValued MeasureTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

open scoped RealInnerProductSpace
variable {m n Q : ℕ} [NeZero m] {x : Source m} {R : ℝ}
  {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "X" => Source m
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)

example (hf : MemMetricSobolev (ball x R) 2 f)
    (hd : ∀ᵐ y ∂volume.restrict (ball x R), HasApproxQFDerivAt f (a y) (L y) y) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ D,
      HasSphereDirichletEnergy r (fun θ : S => f (x + r • θ.val)) D ∧
      D ≤ r^(m-1) * ∫ θ : S, dlsSheetEnergy (L (x + r • θ.val)) -
        dlsNormalEnergy x (x + r • θ.val) (L (x + r • θ.val)) ∂σ :=
  dls_sphere_slicing hf hd

example {G : X → X} {u : X → ℝ} (hu : MemLp u 2 (volume.restrict (ball x R)))
    (hG : MemLp G 2 (volume.restrict (ball x R)))
    (hd : ∀ j, IsWeakPartial (ball x R) u (fun y => G y j) j) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ j, IsWeakSpherePartial
      (fun θ : S => u (x+r • θ.val))
      (fun θ : S => r * ⟪G (x+r • θ.val),dlsSphereVector j θ⟫) j := by
  filter_upwards [dls_scalar_sphere_restriction hu hG hd] with r hr j
  exact (hr.2 j).2

assert_no_sorry LeanGeometry.QValued.dls_memLp_sphere
assert_no_sorry LeanGeometry.QValued.dls_memLp_sphere_vector
assert_no_sorry LeanGeometry.QValued.dls_ae_slice_form_all
assert_no_sorry LeanGeometry.QValued.dlsSliceField
assert_no_sorry LeanGeometry.QValued.dlsSliceField_smooth
assert_no_sorry LeanGeometry.QValued.dlsSliceField_polar
assert_no_sorry LeanGeometry.QValued.dlsSliceField_orthogonal
assert_no_sorry LeanGeometry.QValued.dls_sum_coord_apply
assert_no_sorry LeanGeometry.QValued.dlsSliceField_div
assert_no_sorry LeanGeometry.QValued.dls_radial_unit_polar
assert_no_sorry LeanGeometry.QValued.dls_sphere_frame_energy
assert_no_sorry LeanGeometry.QValued.dlsSliceMajorant
assert_no_sorry LeanGeometry.QValued.dls_slice_majorant_memLp
assert_no_sorry LeanGeometry.QValued.dlsSliceForm
assert_no_sorry LeanGeometry.QValued.dls_ae_slice_form
assert_no_sorry LeanGeometry.QValued.dls_probe_directional_bound
assert_no_sorry LeanGeometry.QValued.dlsSphereVector_continuous
assert_no_sorry LeanGeometry.QValued.dls_sphere_test_continuous
assert_no_sorry LeanGeometry.QValued.dls_sphere_integrable_mul
assert_no_sorry LeanGeometry.QValued.dlsSlicePartial
assert_no_sorry LeanGeometry.QValued.dls_memLp_slicePartial
assert_no_sorry LeanGeometry.QValued.dls_scalar_sphere_restriction
assert_no_sorry LeanGeometry.QValued.dls_sphere_bound_iff_dense
assert_no_sorry LeanGeometry.QValued.dls_slice_majorant_energy
assert_no_sorry LeanGeometry.QValued.dls_sphere_slice_bound
assert_no_sorry LeanGeometry.QValued.dls_sphere_slicing

end LeanGeometryTests.QValuedSphereSlicing
