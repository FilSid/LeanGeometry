module

import LeanGeometry.Geometry.Kahler.ReebConstants
import Mathlib.Util.AssertNoSorry

/-! The Reeb-invariant elements are exactly the constants. Positive
weight functions vanish at the vertex and on every backward limit. -/

open LeanGeometry.Kahler Filter
open scoped Topology

variable {R : Type*} [CommRing R] [Algebra ℂ R] {G : Type*} [CommMonoid G]
    {A : G →* (R →ₐ[ℂ] R)} {δ : ℝ → G}

example [IsReduced R] [Algebra.FiniteType ℂ R] (a : R) (ha : ∀ χ : R →ₐ[ℂ] ℂ, χ a = 0) :
    a = 0 :=
  eq_of_complex_characters fun χ ↦ (ha χ).trans (map_zero χ).symm

example [IsReduced R] [Algebra.FiniteType ℂ R]
    (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o)
    (a : R) : (∀ t, A (δ t) a = a) ↔ ∃ c : ℂ, a = algebraMap ℂ R c := by
  constructor
  · exact fun ha ↦ ⟨o a, h.eq_algebraMap_of_weight_zero o huniq ha⟩
  · rintro ⟨c, rfl⟩ t
    exact (A (δ t)).commutes c

example (h : HasReebDecomposition A δ) (o : R →ₐ[ℂ] ℂ)
    (huniq : ∀ ξ : R →ₐ[ℂ] ℂ, (∀ g a, ξ (A g a) = ξ a) → ξ = o)
    {a : R} {b : ℝ} (hb : 0 < b)
    (ha : ∀ t, A (δ t) a = (Real.exp (b * t) : ℂ) • a) :
    o a = 0 ∧ ∀ χ : R →ₐ[ℂ] ℂ, Tendsto (fun t ↦ χ (A (δ t) a)) atBot (𝓝 0) := by
  have hz := h.vertex_eq_zero_of_pos o huniq hb ha
  exact ⟨hz, fun χ ↦ hz ▸ h.tendsto_character o huniq χ a⟩

assert_no_sorry LeanGeometry.Kahler.eq_of_complex_characters
assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition
assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.tendsto_character
assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.eq_algebraMap_of_weight_zero
assert_no_sorry LeanGeometry.Kahler.HasReebDecomposition.vertex_eq_zero_of_pos
