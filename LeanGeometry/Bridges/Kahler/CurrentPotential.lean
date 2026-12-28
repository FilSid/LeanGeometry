module

public import LeanGeometry.Bridges.Kahler.WeakPotentialTests
public import LeanGeometry.Geometry.Kahler.CurrentTest
public import LeanGeometry.Bridges.Kahler.ConeVolume

/-! # Testing a current with locally bounded potentials

Use scalar test functions times constant coefficient forms on an
affine embedding. In dimension n+1 there are n such (1,1) factors.
Each component is normalized by (n+1)!. The local potentials on the
variety enter the integrals only through their regular restrictions.
The restriction of the given current to the smooth part is tested
independently in its Euclidean charts.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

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

/-- A bounded local potential for the given coefficient tests T.
The scalar integrals describe the current on the whole neighbourhood,
including singular points. The chart equations describe its smooth
restriction. No smooth representative for ψ is assumed. -/
@[expose] def HasLocalPotential (hw : IsPositiveForm w)
    (j : X → Y) (hj : Continuous j) (p : Y → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (T : Coeff → Test →+ ℂ) (U : Opens Y) (ψ : X → ℝ) : Prop :=
  @Measurable X ℝ (borel X) _ ψ ∧ (∃ C : ℝ, ∀ x, j x ∈ U → |ψ x| ≤ C) ∧
  IsWeakPotential w ⟨j ⁻¹' U,U.isOpen.preimage hj⟩ ψ ∧
  ∀ (B : Coeff) (η : Test), tsupport (η ∘ p) ⊆ U →
    T B η = ∫ x, currentTest w (p ∘ j) hp ψ B η x ∂μ(w,hw)

/-- A single potential for the entire current. Integrability on every
test is required, including for support meeting the singular locus. -/
@[expose] def IsCurrentHessian (hw : IsPositiveForm w)
    (j : X → Y) (p : Y → W)
    (hp : ∀ (e : Chart (n + 1) X) z, z ∈ e.val.target →
      ContDiffAt ℂ ω ((p ∘ j) ∘ e.val.symm) z)
    (T : Coeff → Test →+ ℂ) (F : Y → ℝ) : Prop :=
  ∀ (B : Coeff) (η : Test),
    let D := currentTest w (p ∘ j) hp (F ∘ j) B η
    Integrable D μ(w,hw) ∧ T B η = ∫ x, D x ∂μ(w,hw)

end LeanGeometry.Kahler.IsPositiveForm
