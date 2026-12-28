module

public import LeanGeometry.Bridges.Kahler.AffineRemoval
public import LeanGeometry.Geometry.Kahler.AmbientTestIntegral
import LeanGeometry.Bridges.Kahler.MixedRepresentative

/-! # Ambient test coefficients for the given local potential

The original potential need only agree almost everywhere on the
regular set with a smooth solution of the Hessian equation. Transfer
all scalar tests to the regular locus and polarize the linear factors.
This covers complex matrix tuples, including nonsymmetric slots.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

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

/-- All ambient test coefficients, with no integrability or weak
mixed identity in the assumptions. The function F may be shifted
by any constant if the regular potential is shifted with it. -/
theorem integral_affine_of_representative (hw : IsPositiveForm w)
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
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  refine integral_ambientMixedDensity_eq μ(w,hw) w (ddC _ X t) (p ∘ j) hchart f ψ ?_ B
  intro a
  let u₀ (i : Fin n) := ∑ k, a i k • p₀ k
  let u (y : Y) := Matrix.of a *ᵥ p y
  have hu (z : Y) (i : Fin n) : u z i = χ z (u₀ i) := by
    simp [u,u₀,Matrix.mulVec,dotProduct,hcoord,map_smul]
  have hc' := contDiffAt_linear_projection (p ∘ j) hchart a
  refine hw.integral_eq_of_affine_test hj hF hdim χ hsmooth p₀ hgen hcoord hp hchart
    u₀ u hu hc' f hf he hU ψ hm.aestronglyMeasurable hb η hη hc t ht hK hKU ?_
  refine hw.integral_mixed_of_representative _ ?_ (hU.preimage hj.continuous) ψ g ha hg
  exact fun i e z hz ↦ posSemidef_metricMatrix_ddC_sq (u ∘ j) i _
    (smoothProjectionSq_apply _ hc' i) e hz ((hc' e z hz).of_le (by simp))

end LeanGeometry.Kahler.IsPositiveForm
