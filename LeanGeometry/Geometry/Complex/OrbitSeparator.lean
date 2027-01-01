module

public import LeanGeometry.Geometry.Complex.OrbitMomentInvariance
public import Mathlib.Data.Fintype.Sum
import LeanGeometry.Geometry.Complex.ShiftedCoordinateProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-! # A common orbit separator for the centered coordinates -/

public section
namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)

/-- Each copy of the group contributes the same separating product over
the nonidentity elements. The two identity factors supply one and the
centered coordinate. -/
theorem exists_orbit_separator_sq_mul_coord (x : E) :
    ∃ P : E → ℂ, ContDiff ℂ ω P ∧ P x ≠ 0 ∧
      (∀ g : H, ρ g x ≠ x → P (ρ g x) = 0) ∧
      ∀ j : Fin n, ∃ (a : H ⊕ H → Option (Fin n)) (b : H ⊕ H → ℂ),
        ∀ y : E, P y ^ 2 * (y j - x j) = ∏ i, ((a i).elim 1 y - b i) := by
  let s := ({(1 : H)}ᶜ : Finset H)
  obtain ⟨a, b, hx, hz⟩ :=
    exists_prod_shifted_coord_ne_zero x (fun g : s ↦ ρ g.val x)
  let P := fun y : E ↦ ∏ g : s, ((a g).elim 1 y - b g)
  refine ⟨P, ?_, hx, ?_, ?_⟩
  · unfold P
    refine contDiff_prod fun g _ ↦ ContDiff.sub ?_ contDiff_const
    cases a g with
    | none => exact contDiff_const
    | some j => exact contDiff_pi.mp (show ContDiff ℂ ω (id : E → E) from contDiff_id) j
  · intro g hg
    have h : g ≠ 1 := by
      rintro rfl
      apply hg
      rw [map_one]
      rfl
    exact hz ⟨g, by simp [s, h]⟩ hg
  let A (k : Option (Fin n)) (g : H) := if h : g ∈ s then a ⟨g, h⟩ else k
  let B (c : ℂ) (g : H) := if h : g ∈ s then b ⟨g, h⟩ else c
  intro j
  refine ⟨Sum.elim (A none) (A (some j)), Sum.elim (B 0) (B (x j)), fun y ↦ ?_⟩
  have he (k : Option (Fin n)) (c : ℂ) :
      (∏ g : H, ((A k g).elim 1 y - B c g)) = P y * (k.elim 1 y - c) := by
    have h₁ : (1 : H) ∉ s := by simp [s]
    rw [Fintype.prod_eq_prod_compl_mul 1, ← Finset.prod_coe_sort s,
      show A k 1 = k from dite_eq_right h₁, show B c 1 = c from dite_eq_right h₁]
    refine congrArg (· * (k.elim 1 y - c)) (Finset.prod_congr rfl fun g _ ↦ ?_)
    simp only [A, B, dite_eq_left g.property]
  rw [Fintype.prod_sum_type]
  calc
    _ = P y * (1 - 0) * (P y * (y j - x j)) := by rw [sub_zero, mul_one, sq, mul_assoc]
    _ = _ := congrArg₂ (· * ·) (he none 0).symm (he (some j) (x j)).symm

end LeanGeometry
