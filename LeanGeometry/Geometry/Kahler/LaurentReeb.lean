module

public import LeanGeometry.Geometry.Kahler.ReebConstants
public import LeanGeometry.Geometry.Kahler.LaurentCoaction
import LeanGeometry.Geometry.Kahler.CartierWeights

/-! # Positive Reeb decomposition of the coordinate ring

The torus action on the affine coordinate ring is given by a Laurent
coaction. A positive pairing with each nontrivial occurring character
gives the Reeb decomposition. Trivial characters are fixed by the
entire torus and have weight zero.
-/

public section
namespace LeanGeometry.Kahler

open scoped TensorProduct

variable {l : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
local notation "G" => (Fin l → ℂˣ)
local notation "L" => AddMonoidAlgebra ℂ (Fin l → ℤ)

/-- A positive generator of the split torus gives a nonnegative
weight decomposition on regular functions. Positivity is tested
only on characters with a nonzero eigenvector in the ring. -/
theorem hasReebDecomposition_of_laurent (A : G →* (R →ₐ[ℂ] R))
    (ρ : R →ₗ[ℂ] R ⊗[ℂ] L) (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → G) (w : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (w i * z))
    (hpos : ∀ (ξ : G →* ℂ) (r : ℝ) (a : R), a ≠ 0 → ξ ≠ 1 →
      (∀ g, A g a = ξ g • a) → (∀ z, ξ (δ z) = Complex.exp (r * z)) → 0 < r) :
    HasReebDecomposition A (fun t ↦ δ t) := by
  let B : G →* Module.End ℂ R := {
    toFun := fun g ↦ (A g).toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  intro a
  obtain ⟨S, u, hu, hr⟩ := exists_character_expansion (ρ a) δ w hδ
  have hb (g : G) : B g a = ∑ ξ ∈ S, ξ g • u ξ := (hρ g a).trans (hu g)
  have he (g : G) (ξ : ↥S) : A g (u ξ) = ξ.val g • u ξ :=
    eigen_of_character_expansion B a S u hb g ξ ξ.property
  have hex (ξ : ↥S) : ∃ r : ℝ, 0 ≤ r ∧
      (∀ t : ℝ, A (δ t) (u ξ) = (Real.exp (r * t) : ℂ) • u ξ) ∧
      (r = 0 → ∀ g, A g (u ξ) = u ξ) := by
    by_cases h : u ξ = 0 ∨ ξ.val = 1
    · have hf (g : G) : A g (u ξ) = u ξ := by
        rw [he]
        rcases h with h | h <;> simp [h]
      exact ⟨0, le_rfl, fun t ↦ by simp [hf], fun _ ↦ hf⟩
    · obtain ⟨r, hξ⟩ := hr ξ ξ.property
      have hp := hpos ξ r (u ξ) (not_or.mp h).1 (not_or.mp h).2 (fun g ↦ he g ξ) hξ
      refine ⟨r, hp.le, fun t ↦ ?_, fun hr ↦ (hp.ne' hr).elim⟩
      rw [he, hξ, Complex.ofReal_exp, Complex.ofReal_mul]
  choose r hn hs hf using hex
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨Fintype.card ↥S, fun i ↦ u (e i), r ∘ e, ?_, fun i ↦ hn (e i),
    fun i ↦ hs (e i), fun i ↦ hf (e i)⟩
  rw [e.sum_comp (fun ξ : ↥S ↦ u ξ), Finset.sum_coe_sort]
  simpa using hb 1

end LeanGeometry.Kahler
