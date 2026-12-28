module

import LeanGeometry.Bridges.Kahler.AffineRemoval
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
    (u₀ : Fin n → R) (u : Y → Fin n → ℂ) (hu : ∀ z i, u z i = χ z (u₀ i))
    (ha : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((u ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w)
    (he : ∀ x, F (j x) = f x) {U : Set Y} (hU : IsOpen U)
    (ψ : X → ℝ) (hm : letI : MeasurableSpace X := borel X
      AEStronglyMeasurable ψ (μ(w,hw).restrict (j ⁻¹' U)))
    {M : ℝ} (hb : ∀ x, j x ∈ U → |ψ x| ≤ M)
    (η : (Fin d → ℂ) → ℝ) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (t : FunR) (ht : ∀ x, t x = η (p (j x)))
    (hK : IsCompact (tsupport (η ∘ p))) (hKU : tsupport (η ∘ p) ⊆ U) :
    let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
    let D := mixedDensity w (Fin.cons (ddC _ X t) B)
    (∀ p : FunR, HasCompactSupport p → tsupport p ⊆ j ⁻¹' U →
      (∫ x, ψ x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ(w,hw)) =
        ∫ x, p x * mixedDensity w (Fin.cons w B) x ∂μ(w,hw)) →
    Integrable (fun x ↦ f x * D x) μ(w,hw) ∧
    Integrable (fun x ↦ ψ x * D x) μ(w,hw) ∧
    (∫ x, f x * D x ∂μ(w,hw)) = ∫ x, ψ x * D x ∂μ(w,hw) := by
  exact hw.integral_eq_of_affine_test hj hF hdim χ hsmooth p₀ hgen hcoord hp hchart u₀ u hu ha f hf he hU ψ hm hb η hη hc t ht hK hKU

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_eq_of_affine_test
