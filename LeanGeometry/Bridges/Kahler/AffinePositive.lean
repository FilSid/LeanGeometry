module

public import LeanGeometry.Bridges.Kahler.ProjectionPositive
public import LeanGeometry.Geometry.Kahler.CurrentTest
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Smooth.Locus
import LeanGeometry.Bridges.Kahler.SingularPolynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Positivity of the affine potential current

Given a tuple of ambient linear forms, the corresponding functions
on the affine space come from a tuple in the coordinate ring. The
codimension of the singular locus supplies a polynomial for removing
the cutoff. No positivity assumption on the original current is used.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix MeasureTheory Set Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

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

/-- The coefficient of the potential current on a nonnegative scalar
test and a tuple of squared ambient linear forms is real and nonnegative. -/
theorem integral_affine_rank_one_nonneg (hw : IsPositiveForm w)
    (hj : IsInducing j) (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : Continuous p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w) (t : FunR) (ht : ∀ x, 0 ≤ t x)
    {K : Set Y} (hK : IsCompact K) (hs : tsupport t ⊆ j ⁻¹' K)
    (a : Fin n → Fin d → ℂ) :
    let D := ambientMixedDensity w (ddC _ X t) (p ∘ j)
      (fun i ↦ vecMulVec (star (a i)) (a i))
    Integrable (fun x ↦ (f x : ℂ) * D x) μ(w,hw) →
      0 ≤ ∫ x, (f x : ℂ) * D x ∂μ(w,hw) := by
  intro D hi
  let u₀ (i : Fin n) := ∑ k, a i k • p₀ k
  let u (y : Y) := Matrix.of a *ᵥ p y
  have hu (z : Y) : u z = χ z ∘ u₀ := by
    funext i
    simp [u, u₀, Matrix.mulVec, dotProduct, hcoord, map_smul]
  have hc : Continuous u := (Matrix.toLin' (Matrix.of a)).toContinuousLinearMap.continuous.comp hp
  have ha := contDiffAt_linear_projection (p ∘ j) hchart a
  obtain ⟨P, hP, hz⟩ := exists_polynomial_vanishing_on_singular hdim le_rfl u₀
  have hv (z : Y) (h : z ∉ range j) : MvPolynomial.eval (u z) P = 0 := by
    rw [hsmooth] at h
    rw [hu]
    exact hz (χ z) h
  let B := fun i ↦ ddC _ X (smoothProjectionSq (u ∘ j) ha i)
  let D' := mixedDensity w (Fin.cons (ddC _ X t) B)
  have he : (fun x ↦ (f x : ℂ) * D x) = fun x ↦ (↑(f x * D' x) : ℂ) := by
    funext x
    rw [Complex.ofReal_mul]
    exact congrArg (fun c : ℂ ↦ (f x : ℂ) * c)
      (ambientMixedDensity_rank_one w (ddC _ X t) (p ∘ j) hchart a x)
  rw [he] at hi ⊢
  rw [integral_complex_ofReal]
  have hi' : Integrable (fun x ↦ f x * D' x) μ(w,hw) := (Integrable.iff_ofReal (𝕜 := ℂ)).mpr hi
  exact Complex.nonneg_iff.mpr
    ⟨hw.integral_projection_test_nonneg hj u hc ha P hP hv f hf t ht hK hs hi', rfl⟩

open TopologicalSpace
open scoped Distributions

local notation "W" => (Fin d → ℂ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)

/-- Positivity on the actual scalar current test in the ambient space.
The test may meet the singular locus. -/
theorem integral_currentTest_rank_one_nonneg (hw : IsPositiveForm w) (hj : IsInducing j)
    (hdim : ringKrullDim R = ↑(n + 1 : ℕ)) (χ : Y → R →ₐ[ℂ] ℂ)
    (hsmooth : range j = {y | (⟨RingHom.ker (χ y).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R})
    (p₀ : Fin d → R) (hcoord : ∀ y i, p y i = χ y (p₀ i)) (hp : Continuous p)
    (hchart : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (f : FunR) (hf : ddC _ X f = w) (η : Test) (hη : ∀ z, 0 ≤ η z)
    (hK : IsCompact (tsupport (η ∘ p))) (a : Fin n → W) :
    let D := currentTest w (p ∘ j) hchart f (fun i ↦ vecMulVec (star (a i)) (a i)) η
    Integrable D μ(w,hw) → 0 ≤ ∫ x, D x ∂μ(w,hw) := by
  let t : FunR := ⟨η ∘ (p ∘ j), contMDiff_comp_projection _ _ η.contDiff hchart⟩
  have hs : tsupport t ⊆ j ⁻¹' tsupport (η ∘ p) :=
    tsupport_comp_subset_preimage (η ∘ p) hj.continuous
  exact hw.integral_affine_rank_one_nonneg hj hdim χ hsmooth p₀ hcoord hp hchart f hf t
    (fun x ↦ hη (p (j x))) hK hs a

end LeanGeometry.Kahler.IsPositiveForm
