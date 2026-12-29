module

public import LeanGeometry.KahlerRicciFlow.ChartForcing
import LeanGeometry.Analysis.PDE.ParabolicExtension

/-!
# Smooth coordinate approximations for the forcing in KAWA (3.7)

The order-zero graph norm controls both the values and the parabolic Hölder
differences on each coordinate cylinder. Extension and smoothing preserve both
bounds, including when the time variable reaches an endpoint of the interval.
-/

public section
namespace KAWA
open Set Filter LeanGeometry
open scoped ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "J" => Icc (0 : ℝ) 1
variable {s : Finset X} {e : X → Chart n X} {K : X → Set (Fin n → ℂ)} {α : ℝ}

/-- Smooth the restriction of a forcing term to a single coordinate cylinder.
The approximants are defined on all coordinate space-time with the same bounds.
Their convergence on the given cylinder is uniform in both space and time. -/
theorem exists_forcing_mollifier (hα : 0 < α) (hl : α ≤ 1)
    (r : ↥(chartForcing s e K α)) (i : ↥s) :
    ∃ u : ℕ → V × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧ (∀ j p, ‖u j p‖ ≤ ‖r‖) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ ‖r‖ * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ K i, ∀ t : ↥J,
        ‖u j (z,t.val) - r.val.1 ((e i).val.symm z,t)‖ ≤ ε := by
  let f : ↥(K i ×ˢ J) → ℝ := fun p ↦
    r.val.1 ((e i).val.symm p.val.1, ⟨p.val.2,p.property.2⟩)
  have hr := (holderGraph.norm_le_iff r (norm_nonneg _)).mp le_rfl
  have hC : ∀ p, ‖f p‖ ≤ ‖r‖ := fun p ↦
    hr.1 ((e i).val.symm p.val.1, ⟨p.val.2,p.property.2⟩)
  have hK : ∀ p q, ‖f p - f q‖ ≤ ‖r‖ *
      (dist p.val.1 q.val.1 ^ 2 + |p.val.2 - q.val.2|) ^ (α / 2) := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have hd : 0 < (dist p.val.1 q.val.1 ^ 2 + |p.val.2 - q.val.2|) ^ (α / 2) := by
      apply Real.rpow_pos_of_pos
      by_cases hx : p.val.1 = q.val.1
      · have ht : p.val.2 ≠ q.val.2 := fun ht ↦ hpq (Subtype.ext (Prod.ext hx ht))
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr ht))
      exact add_pos_of_pos_of_nonneg (pow_pos (dist_pos.mpr hx) _) (abs_nonneg _)
    have hb : ‖(f p - f q) / (dist p.val.1 q.val.1 ^ 2 +
        |p.val.2 - q.val.2|) ^ (α / 2)‖ ≤ ‖r‖ :=
      hr.2 ⟨i, ⟨p.val.swap, p.property.2, p.property.1⟩,
        ⟨q.val.swap, q.property.2, q.property.1⟩⟩
    rw [norm_div, Real.norm_of_nonneg hd.le] at hb
    exact (div_le_iff₀ hd).mp hb
  obtain ⟨u, hs, hu, hv, ht⟩ := exists_smooth_parabolic_approximation_on hα hl
    (norm_nonneg r) (norm_nonneg r) (K i ×ˢ J) f hC hK
  refine ⟨u, hs, hu, hv, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with j hj z hz t
  rw [← dist_eq_norm, dist_comm]
  exact (hj ⟨(z,t.val),hz,t.property⟩).le

end KAWA
