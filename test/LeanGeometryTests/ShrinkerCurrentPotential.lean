module

import LeanGeometry.Bridges.Kahler.CurrentPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set Topology TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Topology Distributions

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}
local notation "W" => (Fin d → ℂ)
local notation "Test" => 𝓓((⊤ : Opens W), ℝ)
local notation "Coeff" => (Fin n → Matrix (Fin d) (Fin d) ℂ)

example (hw : IsPositiveForm w)
    (j : X → Y) (hj : Continuous j) (p : Y → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (T : Coeff → Test →+ ℂ) (U : Opens Y) (ψ : X → ℝ) :
    hw.HasLocalPotential j hj p hp T U ψ ↔
    @Measurable X ℝ (borel X) _ ψ ∧ (∃ C : ℝ, ∀ x, j x ∈ U → |ψ x| ≤ C) ∧
    IsWeakPotential w ⟨j ⁻¹' U,U.isOpen.preimage hj⟩ ψ ∧
    ∀ (B : Coeff) (η : Test), tsupport (η ∘ p) ⊆ U →
      T B η = ∫ x, currentTest w (p ∘ j) hp ψ B η x ∂μ(w,hw) := Iff.rfl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.HasLocalPotential

example (hw : IsPositiveForm w)
    (j : X → Y) (p : Y → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (T : Coeff → Test →+ ℂ) (F : Y → ℝ) :
    hw.IsCurrentHessian j p hp T F ↔
    ∀ (B : Coeff) (η : Test),
      let D := currentTest w (p ∘ j) hp (F ∘ j) B η
      Integrable D μ(w,hw) ∧ T B η = ∫ x, D x ∂μ(w,hw) := Iff.rfl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsCurrentHessian
