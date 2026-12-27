module

import LeanGeometry.KahlerRicciFlow.PotentialAndVolume
import LeanGeometry.KahlerRicciFlow.CalabiYau
import LeanGeometryTests.Kahler.Integration.VolumeCriterion
import Mathlib.Util.AssertNoSorry

#check KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

example : KahlerIntegration.UniformVolumeCriterion :=
  @KAWA.IsKahlerRicciFlowOn.bounded_topPower_iff_deRham_firstChern_zero

open KAWA Polynomial MeasureTheory
example {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {p : α → Polynomial ℝ}
    (hdeg : ∀ x, (p x).degree < ↑(n+1))
    (hi : ∀ t, Integrable (fun x ↦ (p x).eval t) μ)
    {c : ℝ} (hc : ∀ t, (∫ x, (p x).eval t ∂μ) = c)
    {k : ℕ} (hk : k ≠ 0) :
    (∫ x, (p x).coeff k ∂μ) = 0 :=
  integral_coeff_eq_zero_of_constant hdeg hi hc hk

assert_no_sorry KAWA.integral_coeff_eq_zero_of_constant
#print axioms KAWA.integral_coeff_eq_zero_of_constant
