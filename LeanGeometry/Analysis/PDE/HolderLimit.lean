module

public import LeanGeometry.Analysis.PDE.HolderGraph

/-!
# Limits of bounded weighted differences

A uniform bound on a family of Hölder graphs passes to pointwise limits.
Uniform convergence of the values improves to convergence in the graph
with half the Hölder exponent. Both conclusions allow zero weights.
-/

public section
namespace LeanGeometry.holderGraph

open Filter
open scoped Topology

variable {P Q : Type*} {a b : Q → P} {d w : Q → ℝ}

/-- Uniformly bounded graph elements have graph-valued pointwise limits. -/
theorem exists_of_pointwise (u : ℕ → ↥(holderGraph a b d)) {C : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ C) (f : P → ℝ)
    (hf : ∀ p, Tendsto (fun j ↦ (u j).val.1 p) atTop (𝓝 (f p))) :
    ∃ v : ↥(holderGraph a b d), ∀ p, v.val.1 p = f p := by
  have hC := (norm_nonneg _).trans (hu 0)
  have h j := (norm_le_iff (u j) hC).mp (hu j)
  refine exists_of_bound f (C := C) (fun p ↦ ?_) (fun q ↦ ?_)
  · exact le_of_tendsto (hf p).norm (Eventually.of_forall fun j ↦ (h j).1 p)
  · exact le_of_tendsto (((hf (a q)).sub (hf (b q))).div_const (d q)).norm
      (Eventually.of_forall fun j ↦ (h j).2 q)

private theorem half_bound (hw : ∀ q, d q = w q ^ 2) (u : ↥(holderGraph a b d))
    {C : ℝ} (hu : ‖u‖ ≤ C) (q : Q) :
    ‖(u.val.1 (a q) - u.val.1 (b q)) / w q‖ ≤ Real.sqrt (2 * ‖u.val.1‖ * C) := by
  have hd := ((norm_le_iff u ((norm_nonneg _).trans hu)).mp hu).2 q
  have hp := lp.norm_apply_le_norm ENNReal.top_ne_zero u.val.1
  apply Real.le_sqrt_of_sq_le
  rw [← norm_pow, div_pow, ← hw q, sq, mul_div_assoc, norm_mul]
  have hsub := (norm_sub_le _ _).trans (add_le_add (hp (a q)) (hp (b q)))
  rw [← two_mul] at hsub
  exact mul_le_mul hsub hd (norm_nonneg _) ((norm_nonneg _).trans hsub)

/-- The same values define a graph element with the half-exponent weight. -/
theorem exists_half (hw : ∀ q, d q = w q ^ 2) (u : ↥(holderGraph a b d)) :
    ∃ v : ↥(holderGraph a b w), ∀ p, v.val.1 p = u.val.1 p := by
  refine exists_of_bound _ (C := max ‖u.val.1‖ (Real.sqrt (2 * ‖u.val.1‖ * ‖u‖)))
    (fun p ↦ ?_) (fun q ↦ ?_)
  · exact le_max_of_le_left (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p)
  · exact le_max_of_le_right (half_bound hw u le_rfl q)

/-- A uniform graph bound and uniform decay of the values imply decay in the
half-exponent graph norm. -/
theorem tendsto_half (hw : ∀ q, d q = w q ^ 2) (u : ℕ → ↥(holderGraph a b d)) {C : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ C) (v : ℕ → ↥(holderGraph a b w))
    (hv : ∀ j p, (v j).val.1 p = (u j).val.1 p)
    (hf : Tendsto (fun j ↦ (u j).val.1) atTop (𝓝 0)) : Tendsto v atTop (𝓝 0) := by
  have h j : ‖v j‖ ≤ max ‖(u j).val.1‖ (Real.sqrt (2 * ‖(u j).val.1‖ * C)) := by
    apply (norm_le_iff _ (le_max_of_le_left (norm_nonneg _))).mpr
    constructor
    · intro p
      rw [hv]
      exact le_max_of_le_left (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p)
    · intro q
      rw [hv, hv]
      exact le_max_of_le_right (half_bound hw (u j) (hu j) q)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun j ↦ norm_nonneg _) h
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp hf
  simpa only [mul_zero, zero_mul, Real.sqrt_zero, max_self] using
    hnorm.max ((hnorm.const_mul 2).mul_const C).sqrt

end LeanGeometry.holderGraph
