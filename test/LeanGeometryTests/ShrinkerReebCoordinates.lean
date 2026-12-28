module

import LeanGeometry.Geometry.Kahler.ReebCoordinates
import Mathlib.Util.AssertNoSorry

/-! The homogeneous generators distinguish complex characters, and they
give positive weights for the actual ambient flow. -/

open LeanGeometry.Kahler Set

variable {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsReduced R]
    {G : Type*} [CommMonoid G] {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}

example (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o) :
    ∃ (d : ℕ) (q₀ : Fin d → R) (β : Fin d → ℝ),
      Function.Injective (fun ξ : R →ₐ[ℂ] ℂ ↦ fun k ↦ ξ (q₀ k)) ∧
      (∀ k, 0 < β k) ∧ (∀ k t, A (δ t) (q₀ k) = (Real.exp (β k * t) : ℂ) • q₀ k) ∧
      ∀ k, o (q₀ k) = 0 := by
  obtain ⟨d, q₀, β, hgen, hp, ha, hz⟩ := h.exists_positive_generators o huniq
  refine ⟨d, q₀, β, ?_, hp, ha, hz⟩
  intro χ ξ he
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨k, rfl⟩
  exact congrFun he k

example (h : HasReebDecomposition A δ)
    {Y : Type*} [TopologicalSpace Y] (Ψ : Flow ℝ Y) (χ : Y → R →ₐ[ℂ] ℂ) (o : Y)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = χ o)
    (hact : ∀ y t a, χ (Ψ t y) a = χ y (A (δ t) a)) :
    ∃ (d : ℕ) (q₀ : Fin d → R) (β : Fin d → ℝ),
      Algebra.adjoin ℂ (range q₀) = ⊤ ∧ (∀ k, χ o (q₀ k) = 0) ∧ (∀ k, 0 < β k) ∧
        ∀ y t k, χ (Ψ t y) (q₀ k) = (Real.exp (β k * t) : ℂ) * χ y (q₀ k) := by
  obtain ⟨d, q₀, β, hgen, hz, hp, hs⟩ := h.exists_positive_coordinates Ψ χ o huniq hact
  exact ⟨d, q₀, β, hgen, congrFun hz, hp, hs⟩

assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.exists_positive_generators
assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.exists_positive_coordinates
