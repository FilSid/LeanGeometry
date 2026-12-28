module

import LeanGeometry.Geometry.Kahler.ConeAffineFamily
import Mathlib.Util.AssertNoSorry

/-! A finite tuple of regular functions and a homogeneous family cutting
out the singular locus can use the very same coordinate system. -/

open KAWA LeanGeometry.Kahler Set
open scoped ContDiff

variable {d n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℂ) X]

example (Ψ : Flow ℝ Y) (Φ : Flow ℝ X) (j : X → Y) (hequiv : ∀ t x, j (Φ t x) = Ψ t (j x))
    {q : Y → Fin d → ℂ} {β : Fin d → ℝ}
    (hscale : ∀ y t k, q (Ψ t y) k = (Real.exp (β k * t) : ℂ) * q y k)
    (hq : Continuous q)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((q ∘ j) ∘ e.val.symm) z)
    (q₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range q₀) = ⊤)
    (χ : Y → R →ₐ[ℂ] ℂ) (hcoord : ∀ y k, q y k = χ y (q₀ k))
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    {s : ℕ} (u : Fin s → R) :
    let U := fun y i ↦ χ y (u i)
    Continuous U ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω ((U ∘ j) ∘ e.val.symm) z) ∧
    ∃ (N : ℕ) (H : Y → Fin N → ℂ) (α : Fin N → ℝ),
      Continuous H ∧ (∀ y, H y ≠ 0 ↔ y ∈ range j) ∧
      (∀ (e : Chart n X) z, z ∈ e.val.target →
        ContDiffAt ℂ ω ((H ∘ j) ∘ e.val.symm) z) ∧
      ∀ x t k, H (j (Φ t x)) k = (Real.exp (α k * t) : ℂ) * H (j x) k := by
  have h (i : Fin s) := regular_evaluation q₀ hgen χ hcoord j hq ha (u i)
  exact ⟨continuous_pi fun i ↦ (h i).1,
    fun e z hz ↦ contDiffAt_pi.mpr fun i ↦ (h i).2 e z hz,
    Ψ.exists_homogeneous_family_of_smoothLocus Φ j hequiv hscale hq ha q₀ hgen χ hcoord hsmooth⟩

assert_no_sorry LeanGeometry.Kahler.regular_evaluation
assert_no_sorry Flow.exists_homogeneous_family_of_smoothLocus
