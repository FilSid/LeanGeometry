module

public import LeanGeometry.Bridges.Kahler.DriftComparison
import LeanGeometry.Geometry.Kahler.PotentialCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted comparison with cutoffs of a smooth exhaustion -/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A smooth exhaustion with at most linear squared gradient growth
supplies the cutoffs for the weighted comparison. The exhaustion used
for the cutoffs may be the weight potential. -/
theorem IsPositiveForm.drift_and_gradientSq_eq_zero_of_sublevel_comparison
    (hw : IsPositiveForm w) (f F P v : FunR) {A M : ℝ} (hA : 0 ≤ A)
    (hF : ∀ t, IsCompact {x | F x ≤ t}) (hFG : ∀ x, hw.gradientSq F x ≤ A * (1 + F x))
    (hM : 0 ≤ M) (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x))
    (hi : Integrable (fun x ↦ P x ^ 2 * v x) (hw.weightedVolume f)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 := by
  obtain ⟨C, hC, hcutoffs⟩ := hw.exists_potential_cutoffs F hF
  let B := 1 + 3 * A * C ^ 2
  let R := fun j : ℕ ↦ B * ((j : ℝ) + 1)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hRj (j : ℕ) : (j : ℝ) + 1 ≤ R j :=
    le_mul_of_one_le_left (by positivity) hB
  have hR₁ (j : ℕ) : 1 ≤ R j := (le_add_of_nonneg_left (Nat.cast_nonneg j)).trans (hRj j)
  have hRp (j : ℕ) : 0 < R j := zero_lt_one.trans_le (hR₁ j)
  choose χ δ hc hr h1 h0 hd hpair using fun j ↦ hcutoffs (R j) (hRp j)
  refine hw.drift_and_gradientSq_eq_zero_of_weighted_comparison f P v hM hP hv hD hi χ hc ?_ ?_
  · intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F x))] with j hj
    exact h1 j x (hj.trans ((le_add_of_nonneg_right zero_le_one).trans (hRj j)))
  · intro j x
    have he : hw.gradientSq (χ j) x = δ j x ^ 2 * hw.gradientSq F x := by
      rw [← hw.gradientPair_self, hpair j (χ j), hw.gradientPair_comm F (χ j), hpair j F,
        hw.gradientPair_self]
      ring
    rw [he]
    by_cases hx : F x ≤ 2 * R j
    · have hδ : δ j x ^ 2 ≤ (C / R j) ^ 2 :=
        (sq_le_sq₀ (hd j x).1 (div_nonneg hC (hRp j).le)).2 (hd j x).2.1
      have hgrad : hw.gradientSq F x ≤ A * (3 * R j) :=
        (hFG x).trans (mul_le_mul_of_nonneg_left (by linarith only [hx, hR₁ j]) hA)
      calc
        _ ≤ (C / R j) ^ 2 * (A * (3 * R j)) :=
          mul_le_mul hδ hgrad (hw.gradientSq_nonneg F x) (sq_nonneg _)
        _ = (3 * A * C ^ 2) / R j := by
          field_simp [(hRp j).ne']
        _ ≤ B / R j := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hRp j).le
        _ = 1 / ((j : ℝ) + 1) := by
          dsimp only [R]
          field_simp [hBpos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
    · rw [(hd j x).2.2 (Or.inr (lt_of_not_ge hx)), zero_pow (by decide), zero_mul]
      positivity

end LeanGeometry.Kahler
