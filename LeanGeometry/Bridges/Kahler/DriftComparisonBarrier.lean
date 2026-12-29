module

public import LeanGeometry.Bridges.Kahler.DriftComparisonCutoff
import LeanGeometry.Bridges.Kahler.DriftComparisonBarrierProduct
import LeanGeometry.Geometry.Kahler.ConeLocalEnergy
import Mathlib.Tactic.Linarith

/-! # From a squared-gradient drift inequality to comparison with a barrier -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem gradientSq_mul (hw : IsPositiveForm w) (p q : FunR) (x : X) :
    hw.gradientSq (p * q) x =
      p x ^ 2 * hw.gradientSq q x + q x ^ 2 * hw.gradientSq p x +
        2 * p x * q x * hw.gradientPair p q x := by
  rw [← hw.gradientPair_self, hw.gradientPair_mul_left, hw.gradientPair_comm q (p * q),
    hw.gradientPair_comm p (p * q), hw.gradientPair_mul_left, hw.gradientPair_mul_left,
    hw.gradientPair_self, hw.gradientPair_self, hw.gradientPair_comm q p]
  ring

/-- The quadratic drift inequality of U transfers to v = U/P².
The linear term records the exact difference between kP and L_f P. -/
theorem IsPositiveForm.drift_inequality_of_sq_mul (hw : IsPositiveForm w)
    (f P U v : FunR) {k : ℝ} (hP : ∀ x, 0 < P x) (hU : ∀ x, U x = P x ^ 2 * v x)
    (hB : ∀ x, 4 * k * U x ^ 2 + hw.gradientSq U x ≤ 2 * U x * hw.driftLaplacian f U x)
    (x : X) :
    P x ^ 2 * hw.gradientSq v x + 4 * P x * v x ^ 2 * (k * P x - hw.driftLaplacian f P x) ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x) := by
  have hEq : U = P * P * v := by
    ext y
    simpa only [ContMDiffMap.coe_mul, Pi.mul_apply, pow_two] using hU y
  have hK := hB x
  simp only [hEq, hw.driftLaplacian_mul, gradientSq_mul, hw.gradientPair_mul_left,
    hw.gradientPair_self, ContMDiffMap.coe_mul, Pi.mul_apply] at hK
  apply (mul_le_mul_iff_of_pos_left (pow_pos (hP x) 2)).1
  nlinarith only [hK]

variable [T2Space X] [SigmaCompactSpace X]

/-- An integrable U with a quadratic drift inequality yields the exterior
comparison for its ratio v = U/P² whenever the barrier P satisfies L_f P ≤ kP
above the threshold. -/
theorem IsPositiveForm.drift_and_gradientSq_eq_zero_of_comparison_barrier
    (hw : IsPositiveForm w) (f F P U v : FunR) {A M k : ℝ} (hA : 0 ≤ A)
    (hF : ∀ t, IsCompact {x | F x ≤ t}) (hFG : ∀ x, hw.gradientSq F x ≤ A * (1 + F x))
    (hM : 0 ≤ M) (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hU : ∀ x, U x = P x ^ 2 * v x)
    (hB : ∀ x, 4 * k * U x ^ 2 + hw.gradientSq U x ≤ 2 * U x * hw.driftLaplacian f U x)
    (hLP : ∀ x, M < v x → hw.driftLaplacian f P x ≤ k * P x)
    (hi : Integrable (⇑U) (hw.weightedVolume f)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 := by
  refine hw.drift_and_gradientSq_eq_zero_of_sublevel_comparison f F P v hA hF hFG hM hP hv ?_ ?_
  · intro x hx
    have h := hw.drift_inequality_of_sq_mul f P U v hP hU hB x
    have hb : 0 ≤ k * P x - hw.driftLaplacian f P x := sub_nonneg.mpr (hLP x hx)
    exact (le_add_of_nonneg_right (by have hp := hP x; positivity)).trans h
  · change Integrable (fun x ↦ U x) (hw.weightedVolume f) at hi
    simpa only [← hU] using hi

end LeanGeometry.Kahler
