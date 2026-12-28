module

import LeanGeometry.Bridges.Kahler.CurrentPositive
import Mathlib.Util.AssertNoSorry

/-! # Real nonnegative values of the current on ambient rank-one tests -/

open LeanGeometry.Kahler KAWA Matrix Set Topology TopologicalSpace
open scoped ContDiff Manifold ComplexOrder Distributions

variable {n d : ℕ} {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin (n + 1) → ℂ) X] [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X]
    [T2Space X] [SigmaCompactSpace X] [T2Space Y]
    [CommRing R] [Algebra ℂ R] [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]
    {w : ↥(closedForms (n + 1) X)} {j : X → Y} {p : Y → Fin d → ℂ}
local notation "W" => (Fin d → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin (n + 1) → ℂ), X; ℝ⟯
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "Coeff" => (Fin n → Matrix (Fin d) (Fin d) ℂ)

example (hw : IsPositiveForm w) (hj : IsEmbedding j)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ))
    (χ : Y → R →ₐ[ℂ] ℂ) (hsurj : Function.Surjective χ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w) {F : Y → ℝ} (he : ∀ x, F (j x) = f x)
    {T : Coeff → Test →+ ℂ} (hT : hw.IsCurrentHessian j p hchart T F)
    (a : Fin n → W) (η : Test) (hη : ∀ z, 0 ≤ η z) :
    let c := T (fun i ↦ vecMulVec (star (a i)) (a i)) η
    0 ≤ c.re ∧ c.im = 0 := by
  have h := hw.current_nonneg_of_hessian hj hdim χ hsurj hsmooth p₀ hgen hcoord hp
    hchart f hf he hT a η hη
  exact ⟨(Complex.nonneg_iff.mp h).1, (Complex.nonneg_iff.mp h).2.symm⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.current_nonneg_of_hessian
