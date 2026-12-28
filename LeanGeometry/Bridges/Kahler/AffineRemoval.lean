module

public import LeanGeometry.Bridges.Kahler.AmbientRemoval
public import LeanGeometry.Bridges.Kahler.AffineProjectionShell
import LeanGeometry.Bridges.Kahler.SingularPolynomial
import LeanGeometry.Bridges.Kahler.TestMass

/-! # Equality of affine potential tests on a normal variety

The scalar test is smooth and compactly supported in the affine
ambient space. Its support on the variety may meet singularities.
Only the input local potential is used to test the given current.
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

/-- The integrals agree on the ambient test with no mass, projection
or integrability hypothesis. The n auxiliary slots may be any tuple
of regular functions in complex dimension n+1. -/
theorem integral_eq_of_affine_test (hw : IsPositiveForm w)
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
  have heq : u = (fun z i ↦ χ z (u₀ i)) := funext fun z ↦ funext (hu z)
  have hcont : Continuous u := by
    rw [heq]
    exact (regular_tuple_evaluation p₀ hgen χ hcoord j hp.continuous hchart u₀).1
  obtain ⟨P,hP,hz⟩ := exists_polynomial_vanishing_on_singular hdim le_rfl u₀
  have hvan (z : Y) (h : z ∉ range j) : MvPolynomial.eval (u z) P = 0 := by
    rw [hsmooth] at h
    rw [heq]
    exact hz (χ z) h
  have hs : tsupport t ⊆ j ⁻¹' tsupport (η ∘ p) := by
    rw [show (t : X → ℝ) = (η ∘ p) ∘ j from funext ht]
    exact tsupport_comp_subset_preimage _ hj.continuous
  refine hw.integral_eq_of_ambient_support hj.isInducing u hcont ha P hP hvan
    f hf hF.continuous he hU ψ hm hb t hK hKU hs (fun y _ ↦ ?_)
  refine hw.integrableAtFilter_ambient_test hj.isInducing p hchart u ha ?_ η hη hc t ht
  rw [heq]
  exact exists_affine_projection_shells hj hF hdim χ hsmooth p₀ hgen hcoord hp hchart u₀ y

end LeanGeometry.Kahler.IsPositiveForm
