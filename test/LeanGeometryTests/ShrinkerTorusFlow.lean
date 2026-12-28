module

import LeanGeometry.Geometry.Kahler.TorusFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Topology Filter
open scoped ContDiff Manifold TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℂ R]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d n l : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "G" => (Fin l → ℂˣ)
local notation "L" => AddMonoidAlgebra ℂ (Fin l → ℤ)

example (hw : IsPositiveForm w) {f : FunR}
    {j : X → Y} (hj : IsEmbedding j)
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y |
      (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
        Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    {p : Y → Fin d → ℂ} (hcoord : ∀ y k, p y k = χ y (p₀ k))
    (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (hlift : ∀ (e : Chart n X) x, x ∈ e.val.source →
      ∃ l : (Fin d → ℂ) → V, ContDiffAt ℂ ω l (p (j x)) ∧ (l ∘ p ∘ j) =ᶠ[𝓝 x] e.val)
    (A : G →* (R →ₐ[ℂ] R)) (ρ : R →ₗ[ℂ] R ⊗[ℂ] L)
    (hρ : ∀ g a, A g a = splitTorusEval R g (ρ a))
    (δ : ℂ → G) (b : Fin l → ℝ) (hδ : ∀ z i, (δ z i : ℂ) = Complex.exp (b i * z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ fun k ↦ χ (j x) (A (δ (t * Complex.I)) (p₀ k)))
        (fderiv ℂ ((p ∘ j) ∘ e.val.symm) (e.val x) (Complex.I • hw.chartGradient f e (e.val x))) 0) :
    ∃ (P : Flow ℂ Y) (Q : Flow ℂ X),
      (∀ y t a, χ (P t y) a = χ y (A (δ t) a)) ∧
      (∀ t x, j (Q t x) = P t (j x)) ∧
      (∀ x (e : Chart n X), x ∈ e.val.source →
        HasDerivAt (fun t : ℝ ↦ e.val (Q (t * Complex.I) x))
          (Complex.I • hw.chartGradient f e (e.val x)) 0) ∧
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) ∧
    (∀ x t (e : Chart n X), realTime Q t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (realTime Q u x))
        (hw.chartGradient f e (e.val (realTime Q t x))) t) ∧
    ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      realTime Q t (e.val.symm z) ∈ g.val.source →
      let B := fun u ↦ g.val ∘ realTime Q u ∘ e.val.symm
      ContDiffAt ℂ 2 (B t) z ∧ ContDiffAt ℝ 2 (Function.uncurry B) (t,z) := by
  exact hw.exists_torus_flow hj χ hsurj hsmooth p₀ hgen hcoord hp hchart hlift A ρ hρ δ b hδ hξ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_torus_flow
