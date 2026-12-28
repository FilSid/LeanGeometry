module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Extracting eigensections from the orbit of a section

For a linear representation with a finite character expansion of one
orbit, independence of characters identifies the coefficient vectors
as eigensections. Only the characters occurring in the expansion need
to restrict to real weights on the prescribed one-parameter subgroup.
-/

public section
namespace LeanGeometry.Kahler

variable {G : Type*} [CommGroup G] {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem eq_zero_of_character_sum (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M)
    (h : ∀ g : G, ∑ ξ ∈ S, ξ g • u ξ = 0) :
    ∀ ξ ∈ S, u ξ = 0 := by
  intro ξ hξ
  apply (Module.eval_apply_eq_zero_iff ℂ _).mp
  apply LinearMap.ext
  intro φ
  change φ (u ξ) = 0
  refine linearIndependent_iff'.mp (linearIndependent_monoidHom G ℂ) S (fun η ↦ φ (u η))
    ?_ ξ hξ
  funext g
  simpa [Finset.sum_apply, mul_comm] using congrArg φ (h g)

/-- Coefficients in a finite character expansion of an orbit are
eigenvectors for the original action on the whole group. -/
theorem eigen_of_character_expansion (B : G →* Module.End ℂ M)
    (s : M) (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M)
    (h : ∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ) (g : G) :
    ∀ ξ ∈ S, B g (u ξ) = ξ g • u ξ := by
  suffices ∀ ξ ∈ S, B g (u ξ) - ξ g • u ξ = 0 from
    fun ξ hξ ↦ sub_eq_zero.mp (this ξ hξ)
  apply eq_zero_of_character_sum S (fun ξ ↦ B g (u ξ) - ξ g • u ξ)
  intro k
  simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← h]
  rw [← mul_apply_eq_comp, ← map_mul, h, sub_eq_zero]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [map_mul, mul_comm, mul_smul]

/-- Recover eigenvectors summing to the given section. The restricted
weights may be repeated or negative. -/
theorem exists_eigensections_of_character_expansion (B : G →* Module.End ℂ M)
    (δ : ℝ → G) (s : M) (S : Finset (G →* ℂ)) (u : (G →* ℂ) → M)
    (h : ∀ g, B g s = ∑ ξ ∈ S, ξ g • u ξ)
    (hr : ∀ ξ ∈ S, ∃ r : ℝ, ∀ t, ξ (δ t) = (Real.exp (r * t) : ℂ)) :
    ∃ (N : ℕ) (v : Fin N → M) (r : Fin N → ℝ), (∑ i, v i) = s ∧
      ∀ i t, B (δ t) (v i) = (Real.exp (r i * t) : ℂ) • v i := by
  have he := eigen_of_character_expansion B s S u h
  let e := (Fintype.equivFin ↥S).symm
  choose r hr using fun ξ : ↥S ↦ hr ξ ξ.property
  refine ⟨Fintype.card ↥S, fun i ↦ u (e i), r ∘ e, ?_, fun i t ↦ ?_⟩
  · rw [e.sum_comp (fun ξ : ↥S ↦ u ξ), Finset.sum_coe_sort]
    simpa using (h 1).symm
  · rw [he _ _ (e i).property, hr]
    rfl

end LeanGeometry.Kahler
