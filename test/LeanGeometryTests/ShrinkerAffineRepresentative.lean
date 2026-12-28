module

import LeanGeometry.Bridges.Kahler.AffineRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable {Y R : Type*} [TopologicalSpace Y] [T2Space Y] [CommRing R] [Algebra ℂ R]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]
    {j : X → Y} {d : ℕ} {p : Y → Fin d → ℂ}

example (hw : IsPositiveForm w)
    (hj : IsEmbedding j) {F : Y → ℝ} (hF : IsProperMap F)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hgen : Algebra.adjoin ℂ (range p₀) = ⊤)
    (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : IsEmbedding p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w)
    (he : ∀ x, F (j x) = f x) {U : Set Y} (hU : IsOpen U)
    (ψ : X → ℝ) (hm : @Measurable X ℝ (borel X) _ ψ)
    {M : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ M)
    (g : X → ℝ) (ha : letI : MeasurableSpace X := borel X
      ψ =ᵐ[μ(w,hw).restrict (j ⁻¹' U)] g)
    (hg : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target → j (e.val.symm z) ∈ U →
      ContDiffAt ℝ ∞ (g ∘ e.val.symm) z ∧ localDDC (g ∘ e.val.symm) z = w.val e z)
    (η : (Fin d → ℂ) → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (t : FunR) (ht : ∀ x, t x = η (p (j x)))
    (hK : IsCompact (tsupport (η ∘ p))) (hKU : tsupport (η ∘ p) ⊆ U)
    (B : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    let D := ambientMixedDensity w (ddC _ X t) (p ∘ j) B
    Integrable (fun x ↦ (f x : ℂ) * D x) μ(w,hw) ∧
    Integrable (fun x ↦ (ψ x : ℂ) * D x) μ(w,hw) ∧
    (∫ x, (f x : ℂ) * D x ∂μ(w,hw)) = ∫ x, (ψ x : ℂ) * D x ∂μ(w,hw) := by
  exact hw.integral_affine_of_representative hj hF hdim χ hsmooth p₀ hgen hcoord hp hchart f hf he hU ψ hm hb g ha hg η hη hc t ht hK hKU B

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_affine_of_representative
