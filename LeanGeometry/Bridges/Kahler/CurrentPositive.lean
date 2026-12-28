module

public import LeanGeometry.Bridges.Kahler.AffinePositive
public import LeanGeometry.Bridges.Kahler.CurrentPotential
import LeanGeometry.Bridges.Kahler.AffineClosed

/-! # Positivity for a current with a global Hessian potential

The global Hessian identity supplies all required integrability.
Positivity then follows from the smooth metric on the regular locus
and the singular-locus cutoff, on every nonnegative ambient test.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Set Topology TopologicalSpace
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

/-- Positivity is a consequence of the Hessian identity with a
potential for the regular metric. It holds also for scalar tests
whose support meets the singular locus. -/
theorem current_nonneg_of_hessian (hw : IsPositiveForm w) (hj : IsEmbedding j)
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
    0 ≤ T (fun i ↦ vecMulVec (star (a i)) (a i)) η := by
  obtain ⟨hi, h⟩ := hT (fun i ↦ vecMulVec (star (a i)) (a i)) η
  have hK := isCompact_tsupport_comp_affine p₀ hgen χ hsurj hcoord hp η.hasCompactSupport
  rw [show F ∘ j = (f : X → ℝ) from funext he] at hi h
  rw [h]
  exact hw.integral_currentTest_rank_one_nonneg hj.isInducing hdim χ hsmooth p₀ hcoord
    hp.continuous hchart f hf η hη hK a hi

end LeanGeometry.Kahler.IsPositiveForm
