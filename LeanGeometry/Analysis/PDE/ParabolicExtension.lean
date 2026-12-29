module

public import LeanGeometry.Analysis.PDE.ParabolicMollifier
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Extension and smooth approximation of bounded parabolic Hölder data

The parabolic weight is subadditive for exponents in `(0,1]`. The McShane
infimum over the prescribed points together with the constant upper barrier
extends the data with both bounds unchanged, even on an empty set.
Mollification then gives smooth approximations on any coordinate cylinder.
-/

public section
namespace LeanGeometry

open Filter
open scoped ContDiff

variable {E : Type*} {α C K : ℝ}

private theorem parabolic_sqrt_triangle {a b c u v w : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hd : a ≤ b + c) (ht : u ≤ v + w) :
    Real.sqrt (a ^ 2 + u) ≤ Real.sqrt (b ^ 2 + v) + Real.sqrt (c ^ 2 + w) := by
  have hv' := add_nonneg (sq_nonneg b) hv
  have hw' := add_nonneg (sq_nonneg c) hw
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hprod := mul_le_mul
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hv : b ^ 2 ≤ b ^ 2 + v))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hw : c ^ 2 ≤ c ^ 2 + w))
    hc (Real.sqrt_nonneg _)
  refine (add_le_add (pow_le_pow_left₀ ha hd 2) ht).trans ?_
  rw [add_sq, add_sq, Real.sq_sqrt hv', Real.sq_sqrt hw']
  linarith only [hprod]

private theorem parabolic_weight_triangle [PseudoMetricSpace E] (hα : 0 < α) (hα₁ : α ≤ 1)
    (p q r : E × ℝ) :
    (dist p.1 r.1 ^ 2 + |p.2 - r.2|) ^ (α / 2) ≤
      (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2) +
        (dist q.1 r.1 ^ 2 + |q.2 - r.2|) ^ (α / 2) := by
  have h (x y : E × ℝ) :
      (dist x.1 y.1 ^ 2 + |x.2 - y.2|) ^ (α / 2) =
        (Real.sqrt (dist x.1 y.1 ^ 2 + |x.2 - y.2|)) ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (add_nonneg (sq_nonneg _) (abs_nonneg _))]
    congr 1
    ring
  rw [h p r, h p q, h q r]
  have htri := parabolic_sqrt_triangle dist_nonneg dist_nonneg
    (abs_nonneg _) (abs_nonneg _) (dist_triangle p.1 q.1 r.1) (abs_sub_le p.2 q.2 r.2)
  exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) htri hα.le).trans
    (Real.rpow_add_le_add_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hα.le hα₁)

/-- Extend bounded parabolic Hölder data to all space and time. The spatial
variable may belong to an arbitrary pseudometric space. -/
theorem exists_parabolic_extension [PseudoMetricSpace E]
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K)
    (s : Set (E × ℝ)) (f : ↥s → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    ∃ g : E × ℝ → ℝ, (∀ p : ↥s, g p.val = f p) ∧ (∀ p, ‖g p‖ ≤ C) ∧
      (∀ p q, ‖g p - g q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) := by
  let D (p q : E × ℝ) := (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)
  have hD (p q : E × ℝ) : 0 ≤ K * D p q :=
    mul_nonneg hK₀ (Real.rpow_nonneg (add_nonneg (sq_nonneg _) (abs_nonneg _)) _)
  let F (p : E × ℝ) : Option ↥s → ℝ
    | none => C
    | some x => f x + K * D p x.val
  let g (p : E × ℝ) := ⨅ x, F p x
  have hf (x : ↥s) : -C ≤ f x ∧ f x ≤ C := by
    rw [← abs_le, ← Real.norm_eq_abs]
    exact hC x
  have hl (p : E × ℝ) (x : Option ↥s) : -C ≤ F p x := by
    cases x with
    | none => exact neg_le_self hC₀
    | some x => exact (hf x).1.trans (le_add_of_nonneg_right (hD _ _))
  have hb (p : E × ℝ) : BddBelow (Set.range (F p)) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hl p x
  have hu (p : E × ℝ) : g p ≤ C := ciInf_le (hb p) none
  have hdiff (p q : E × ℝ) : g p - g q ≤ K * D p q := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun x ↦ sub_le_iff_le_add.mpr ?_
    cases x with
    | none => exact (hu p).trans (le_add_of_nonneg_right (hD _ _))
    | some x =>
      refine (ciInf_le (hb p) (some x)).trans ?_
      change f x + K * D p x.val ≤ f x + K * D q x.val + K * D p q
      rw [add_assoc, ← mul_add, add_comm (D q x.val)]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (parabolic_weight_triangle hα hα₁ p q x.val) hK₀) _
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p
    apply le_antisymm
    · refine (ciInf_le (hb p.val) (some p)).trans ?_
      change f p + K * D p.val p.val ≤ f p
      simp [D, Real.zero_rpow (half_pos hα).ne']
    · apply le_ciInf
      intro x
      cases x with
      | none => exact (hf p).2
      | some x =>
        apply sub_le_iff_le_add'.mp
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        exact hK p x
  · intro p
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_ciInf (hl p), hu p⟩
  · intro p q
    rw [Real.norm_eq_abs]
    refine abs_sub_le_iff.mpr ⟨hdiff p q, ?_⟩
    simpa only [D, dist_comm q.1 p.1, abs_sub_comm q.2 p.2] using hdiff q p

/-- Uniform smooth approximation on an arbitrary subset with the original
supremum and parabolic Hölder bounds valid on the entire ambient space. -/
theorem exists_smooth_parabolic_approximation_on
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hα : 0 < α) (hα₁ : α ≤ 1) (hC₀ : 0 ≤ C) (hK₀ : 0 ≤ K)
    (s : Set (E × ℝ)) (f : ↥s → ℝ) (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.val.1 q.val.1 ^ 2 +
      |p.val.2 - q.val.2|) ^ (α / 2)) :
    ∃ u : ℕ → E × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j p, ‖u j p‖ ≤ C) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      TendstoUniformly (fun j (p : ↥s) ↦ u j p.val) f atTop := by
  obtain ⟨g, he, hc, hk⟩ := exists_parabolic_extension hα hα₁ hC₀ hK₀ s f hC hK
  obtain ⟨u, hs, hu, hv, ht⟩ := exists_smooth_parabolic_approximation hα g hc hk
  refine ⟨u, hs, hu, hv, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with j hj p
  rw [← he p]
  exact hj p.val

end LeanGeometry
