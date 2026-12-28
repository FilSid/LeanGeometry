module

import LeanGeometry.Geometry.Kahler.FiberVarianceBound
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

example {R B : X → ℝ} {T : X → ℂ}
    (hR : Integrable R μ) (hB : Integrable B μ)
    (hr : ∀ x, 0 ≤ R x) (hb : ∀ x, 0 ≤ B x)
    (h : ∀ x, ‖T x‖ ^ 2 ≤ R x * B x) :
    ‖∫ x, T x ∂μ‖ ^ 2 ≤ (∫ x, R x ∂μ) * (∫ x, B x ∂μ) :=
  norm_integral_sq_le_mul_of_ae hR hB (Eventually.of_forall hr) (Eventually.of_forall hb)
    (Eventually.of_forall h)

assert_no_sorry LeanGeometry.Kahler.norm_integral_sq_le_mul_of_ae
