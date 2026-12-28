module

import LeanGeometry.Geometry.Kahler.ProjectionShellData
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set Filter Topology
open scoped ContDiff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n d k : ℕ}

example [ChartedSpace (Fin (n + 1) → ℂ) X]
    {p : Y → Fin d → ℂ} {j : X → Y} {y : Y} {U : Y → Fin n → ℂ}
    (h : HasProjectionShell p j y U) :
    Continuous U ∧ (∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
      ∀ z, z ∉ range j → MvPolynomial.eval (U z) P = 0) ∧
    ∃ (ζ : (Fin d → ℂ) → ℝ) (ρ : (Fin n → ℂ) → ℝ) (C : Set X),
      IsCompact C ∧ (∀ᶠ z in 𝓝 y, ζ (p z) = 1) ∧ (∀ᶠ z in 𝓝 y, ρ (U z) = 1) ∧
      ∀ x, x ∉ C → ρ (U (j x)) ≠ 0 →
        (∀ᶠ z in 𝓝 (j x), ζ (p z) = 1) ∨ (∀ᶠ z in 𝓝 (j x), ζ (p z) = 0) := by
  obtain ⟨hc, _, hP, ζ, ρ, C, _, _, _, _, hζ, _, _, _, hρ, hC, hcut⟩ := h
  exact ⟨hc, hP, ζ, ρ, C, hC, hζ, hρ, hcut⟩

example [ChartedSpace (Fin n → ℂ) X] {R : Type*}
    [CommRing R] [Algebra ℂ R] (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) {p : Y → Fin d → ℂ} (hcoord : ∀ y i, p y i = χ y (p₀ i))
    (j : X → Y) (hp : Continuous p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (u : Fin k → R) :
    let U := fun z i ↦ χ z (u i)
    Continuous U ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((U ∘ j) ∘ e.val.symm) z :=
  regular_tuple_evaluation p₀ hgen χ hcoord j hp hchart u

assert_no_sorry LeanGeometry.Kahler.HasProjectionShell
assert_no_sorry LeanGeometry.Kahler.regular_tuple_evaluation
