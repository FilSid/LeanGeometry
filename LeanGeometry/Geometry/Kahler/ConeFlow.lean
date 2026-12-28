module

public import Mathlib.Dynamics.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Radial coordinates for a flow with a homogeneous potential

Xu–Zhang, §4. The space here is the punctured regular locus. The splitting
is topological. The metric identity for a Riemannian cone is a separate step.
-/

public section
namespace Flow
open Real Set

variable {X : Type*} [TopologicalSpace X] (Φ : Flow ℝ X) {f : X → ℝ}

/-- Solve the scalar evolution along each orbit, including stationary points. -/
theorem eq_exp_mul_of_hasDerivAt {a : ℝ}
    (h : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (a * f (Φ t x)) t) (x : X) (t : ℝ) :
    f (Φ t x) = exp (a * t) * f x := by
  have hd (s : ℝ) :
      HasDerivAt (fun u ↦ exp (-(a * u)) * f (Φ u x)) 0 s := by
    convert (((hasDerivAt_id' s).const_mul a).neg.exp.mul (h x s)) using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  rw [mul_zero, neg_zero, exp_zero, one_mul, Φ.map_zero_apply, exp_neg] at he
  exact (inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)).mp he

/-- A positive continuous potential with derivative twice its value along the
flow gives a global product chart. Every orbit intersects the unit level
exactly once and the first inverse coordinate is the prescribed radius. -/
theorem exists_radial_homeomorph (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * f (Φ t x)) t) :
    ∃ e : (Ioi (0 : ℝ) × {x // √(2 * f x) = 1}) ≃ₜ X,
      (∀ r p, e (r,p) = Φ (log r.val) p.val) ∧
      (∀ x, (e.symm x).1.val = √(2 * f x)) ∧
      (∀ x, (e.symm x).2.val = Φ (-log (√(2 * f x))) x) := by
  let ρ (x : X) := √(2 * f x)
  have hρ : Continuous ρ := (continuous_const.mul hf).sqrt
  have hpos (x : X) : 0 < ρ x := sqrt_pos.mpr (mul_pos zero_lt_two (hp x))
  have hscale (t : ℝ) (x : X) : ρ (Φ t x) = exp t * ρ x := by
    unfold ρ
    rw [Φ.eq_exp_mul_of_hasDerivAt h, two_mul t, exp_add,
      mul_left_comm (2 : ℝ) _ (f x), sqrt_mul (mul_self_nonneg _), sqrt_mul_self (exp_pos t).le]
  have hunit (x : X) : ρ (Φ (-log (ρ x)) x) = 1 := by
    rw [hscale, exp_neg, exp_log (hpos x), inv_mul_cancel₀ (hpos x).ne']
  let e : (Ioi (0 : ℝ) × {x // ρ x = 1}) ≃ₜ X := {
    toFun := fun q ↦ Φ (log q.1.val) q.2.val
    invFun := fun x ↦ (⟨ρ x, hpos x⟩, ⟨Φ (-log (ρ x)) x, hunit x⟩)
    left_inv := by
      rintro ⟨r,p⟩
      have hr : ρ (Φ (log r.val) p.val) = r.val := by
        rw [hscale, p.property, mul_one, exp_log r.property]
      exact Prod.ext (Subtype.ext hr) (Subtype.ext (by
        change Φ (-log (ρ (Φ (log r.val) p.val))) (Φ (log r.val) p.val) = p.val
        rw [hr, ← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]))
    right_inv := by
      intro x
      change Φ (log (ρ x)) (Φ (-log (ρ x)) x) = x
      rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
    continuous_toFun := Φ.continuous
      ((continuous_subtype_val.comp continuous_fst).log fun q ↦ ne_of_gt q.1.property)
      (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := (hρ.subtype_mk hpos).prodMk
      ((Φ.continuous (hρ.log fun x ↦ (hpos x).ne').neg continuous_id).subtype_mk hunit)
  }
  exact ⟨e, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end Flow
