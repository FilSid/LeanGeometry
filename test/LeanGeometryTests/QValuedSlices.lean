module

import LeanGeometry.GMT.QValued.DLSComplexSlices
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedSlices
open LeanGeometry.QValued Set Metric
open scoped NNReal
section
attribute [local instance] matchingMetric
open MeasureTheory
example {Q n : ℕ} {c : Source 2} {R : ℝ} {f : Source 2 → Sym (Source n) Q}
    (hf : MemMetricSobolev (ball c R) 2 f) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f f :=
  dls_ae_planar_trace hf

end

assert_no_sorry LeanGeometry.QValued.dlsUnitCircle_norm
assert_no_sorry LeanGeometry.QValued.dlsUnitCircle_lipschitz
assert_no_sorry LeanGeometry.QValued.dlsUnitDirection
assert_no_sorry LeanGeometry.QValued.dlsUnitDirection_measurePreserving
assert_no_sorry LeanGeometry.QValued.dlsCirclePoint
assert_no_sorry LeanGeometry.QValued.dlsCirclePoint_dist
assert_no_sorry LeanGeometry.QValued.dls_ae_angles
assert_no_sorry LeanGeometry.QValued.dls_surface_integral_angles
assert_no_sorry LeanGeometry.QValued.dls_integrable_angles
assert_no_sorry LeanGeometry.QValued.dls_ae_boundary_of_angles
assert_no_sorry LeanGeometry.QValued.dls_ae_planar_trace

end LeanGeometryTests.QValuedSlices
