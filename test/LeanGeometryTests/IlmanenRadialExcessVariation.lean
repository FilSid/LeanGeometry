module

import LeanGeometry.Ilmanen1995.RadialExcessVariation
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenRadialExcessVariation

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

example
    {V : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts V]
    {p : E} {R β : ℝ} (hR : 0 < R)
    (harea : ∀ r ∈ Ioc (0:ℝ) R, (surfaceVarifoldMass V).real (ball p r) ≤ Real.pi*2*r^2)
    (hs : ∀ᵐ q ∂V, q.1 ∈ ball p R → ‖(q.1-p)-q.2.val (q.1-p)‖ ≤ (1/4)*‖q.1-p‖)
    (hvar : ∀ (Y : E → E) (w : E → ℝ), ContDiff ℝ 1 Y → Continuous w →
      HasCompactSupport Y → HasCompactSupport w → tsupport Y ⊆ ball p R → tsupport w ⊆ ball p R →
      (∀ x, 0 ≤ w x) → (∀ x, ‖Y x‖ ≤ w x * ‖x-p‖) → (∀ x, w x * ‖x-p‖^4 ≤ R) →
      (∫ q, ‖(q.1-p)-q.2.val (q.1-p)‖^2 *
        (surfaceVarifoldDivergence Y q - w q.1 / 4) ∂V) ≤ 1156 * R * β) :
    (∫ q in Prod.fst ⁻¹' ball p (R/2), ‖(q.1-p)-q.2.val (q.1-p)‖^2 ∂V) ≤
      4624 * R^4 * β :=
  integral_radialExcess_le_of_weighted_variation hR harea hs hvar

assert_no_sorry integral_radialExcess_le_of_weighted_variation

end LeanGeometryTests.IlmanenRadialExcessVariation
