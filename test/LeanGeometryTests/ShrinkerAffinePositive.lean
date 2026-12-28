module

import LeanGeometry.Bridges.Kahler.AffinePositive
import LeanGeometry.Geometry.Kahler.CurrentTest
import Mathlib.Util.AssertNoSorry

/-! # Positivity on the actual ambient current test -/

open LeanGeometry.Kahler KAWA Matrix MeasureTheory Set Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel (n + 1)) (M := X) (realMetricOfPositive a h)

variable {Y R : Type*} [TopologicalSpace Y] [T2Space Y] [CommRing R] [Algebra ℂ R]
    [IsDomain R] [IsIntegrallyClosed R] [Algebra.FiniteType ℂ R]
    {j : X → Y} {d : ℕ} {p : Y → Fin d → ℂ}
local notation "W" => (Fin d → ℂ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)

example (hw : IsPositiveForm w) (hj : IsInducing j)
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
  exact hw.integral_currentTest_rank_one_nonneg hj hdim χ hsmooth p₀ hcoord hp hchart
    f hf η hη hK a

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_affine_rank_one_nonneg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_currentTest_rank_one_nonneg
