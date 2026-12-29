module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Bounded functions with bounded weighted differences

For the forcing term of a parabolic equation the pairs can lie in several
overlapping coordinate cylinders. Store one value per spacetime point,
and one divided difference per pair in each cylinder. The graph is closed
even for weights tending to zero. Division by zero contributes zero on
the diagonal.
-/

public section
namespace LeanGeometry
open Set
open scoped ENNReal

variable {P Q : Type*} (a b : Q → P) (d : Q → ℝ)

local notation "B(" I ")" => lp (fun _ : I ↦ ℝ) ∞

/-- The graph of the weighted difference operator on its bounded domain.
The norm is the maximum of the two suprema. -/
@[expose] noncomputable def holderGraph : Submodule ℝ (B(P) × B(Q)) where
  carrier := {u | ∀ q, u.2 q = (u.1 (a q) - u.1 (b q)) / d q}
  zero_mem' := by
    intro q
    change (0 : ℝ) = (0 - 0) / d q
    simp
  add_mem' := by
    intro u v hu hv q
    change u.2 q + v.2 q = (u.1 (a q) + v.1 (a q) - (u.1 (b q) + v.1 (b q))) / d q
    rw [hu q, hv q, ← add_div, sub_add_sub_comm]
  smul_mem' := by
    intro r u hu q
    change r * u.2 q = (r * u.1 (a q) - r * u.1 (b q)) / d q
    rw [hu q, ← mul_sub, mul_div_assoc]

instance holderGraph_completeSpace : CompleteSpace ↥(holderGraph a b d) := by
  have hc : IsClosed (holderGraph a b d : Set (B(P) × B(Q))) := by
    change IsClosed {u : B(P) × B(Q) | ∀ q, u.2 q = (u.1 (a q) - u.1 (b q)) / d q}
    rw [ofPred_forall]
    apply isClosed_iInter
    intro q
    have he (i : P) : Continuous (fun u : B(P) ↦ u i) :=
      (lp.lipschitzWith_one_eval ∞ i).continuous
    have hq : Continuous (fun u : B(Q) ↦ u q) := (lp.lipschitzWith_one_eval ∞ q).continuous
    exact isClosed_eq (hq.comp continuous_snd)
      ((((he (a q)).comp continuous_fst).sub ((he (b q)).comp continuous_fst)).div_const _)
  exact hc.completeSpace_coe

namespace holderGraph

variable {a b d}

/-- The value function determines the entire graph element. -/
theorem ext {u v : ↥(holderGraph a b d)} (h : ∀ p, u.val.1 p = v.val.1 p) : u = v := by
  apply Subtype.ext
  apply Prod.ext
  · exact lp.ext (funext h)
  · apply lp.ext
    funext q
    rw [u.property q, v.property q, h, h]

/-- Test a bound on the graph norm using only the underlying values. -/
theorem norm_le_iff (u : ↥(holderGraph a b d)) {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ (∀ p, ‖u.val.1 p‖ ≤ C) ∧
      (∀ q, ‖(u.val.1 (a q) - u.val.1 (b q)) / d q‖ ≤ C) := by
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ C ↔ _
  have hu : ∀ q, u.val.2 q = (u.val.1 (a q) - u.val.1 (b q)) / d q := u.property
  simp only [max_le_iff, ← hu]
  exact and_congr
    ⟨fun h p ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p).trans h,
      lp.norm_le_of_forall_le hC⟩
    ⟨fun h q ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ q).trans h,
      lp.norm_le_of_forall_le hC⟩

/-- Simultaneous bounds put a function in the Banach space. -/
theorem exists_of_bound (f : P → ℝ) {C : ℝ} (h : ∀ p, ‖f p‖ ≤ C)
    (hd : ∀ q, ‖(f (a q) - f (b q)) / d q‖ ≤ C) :
    ∃ u : ↥(holderGraph a b d), ∀ p, u.val.1 p = f p := by
  let g := fun q ↦ (f (a q) - f (b q)) / d q
  have hf : Memℓp f ∞ := memℓp_infty ⟨C, forall_mem_range.mpr h⟩
  have hg : Memℓp g ∞ := memℓp_infty ⟨C, forall_mem_range.mpr hd⟩
  exact ⟨⟨(⟨f, hf⟩, ⟨g, hg⟩), fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

end holderGraph
end LeanGeometry
