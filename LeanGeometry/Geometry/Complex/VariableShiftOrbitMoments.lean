module

public import LeanGeometry.Geometry.Complex.OrbitMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-! # Shifted coordinate products with a variable shift -/

public section
namespace LeanGeometry

open scoped ContDiff

variable {H : Type*} [Group H] [Fintype H] [DecidableEq H] {n : ℕ}
    (ρ : ContRepresentation ℂ H (Fin n → ℂ))

local notation "E" => (Fin n → ℂ)
local notation "I" => (H ⊕ H)
local notation "Y" => ((I → Option (Fin n)) → ℂ)

/-- The orbit sum of a product of shifted coordinates is jointly analytic
in the orbit moments and the shift. Coordinates may occur repeatedly. -/
theorem exists_contDiff_orbitMoments_eq_sum_prod_sub
    (k : ℕ) (hk : k ≤ Fintype.card H) (a : Fin k → Fin n) :
    ∃ F : Y × E → ℂ, ContDiff ℂ ω F ∧ ∀ z w : E,
      F (orbitMoments ρ z, w) = ∑ g : H, ∏ i, (w (a i) - ρ g z (a i)) := by
  obtain ⟨e⟩ : Nonempty (Fin k ↪ I) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_sum]
    exact hk.trans (Nat.le_add_right _ _))
  let b (s : Finset (Fin k)) := Function.extend e
    (fun i ↦ if i ∈ s then some (a i) else none) (fun _ ↦ none)
  have he (s : Finset (Fin k)) (z : E) :
      orbitMoments ρ z (b s) = ∑ g : H, ∏ i ∈ s, ρ g z (a i) := by
    unfold orbitMoments
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Fintype.prod_ite_mem s (fun i ↦ ρ g z (a i))]
    symm
    refine Fintype.prod_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      unfold b
      rw [Function.extend_apply' _ _ _ hi]
      rfl
    · intro i
      unfold b
      rw [e.injective.extend_apply]
      by_cases hi : i ∈ s <;> simp [hi]
  let S := (Finset.univ : Finset (Fin k))
  let F : Y × E → ℂ := fun p ↦ ∑ s ∈ S.powerset,
    (-1 : ℂ) ^ s.card * (∏ i ∈ S \ s, p.2 (a i)) * p.1 (b s)
  refine ⟨F, ?_, fun z w ↦ ?_⟩
  · have h₁ : ContDiff ℂ ω (Prod.fst : Y × E → Y) := contDiff_fst
    have h₂ : ContDiff ℂ ω (Prod.snd : Y × E → E) := contDiff_snd
    refine ContDiff.sum fun s _ ↦ ContDiff.mul (ContDiff.mul contDiff_const ?_) ?_
    · exact contDiff_prod fun i _ ↦ contDiff_pi.mp h₂ (a i)
    · exact contDiff_pi.mp h₁ (b s)
  · simp only [F, S, he, Finset.prod_sub]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _

end LeanGeometry
