module

public import LeanGeometry.GMT.Rectifiable.Surface
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Integrality in the surface projection model -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- An integral surface varifold. The full position–plane measure is the
graph pushforward of Hausdorff area with positive integer multiplicity
by a measurable approximate-tangent field on a rectifiable carrier. -/
@[expose] public def IsIntegralSurfaceVarifold (W : Measure (SurfaceVarifoldPoint E)) : Prop :=
  W.Regular ∧ ∃ (A : Set E) (θ : E → ℕ) (τ : A → SurfacePlane E),
    MeasurableSet A ∧ IsCountablySurfaceRectifiable A ∧
    Measurable (fun y ↦ (θ y : ℝ≥0∞)) ∧ Measurable τ ∧
    let ν := (μHE[2] : Measure E).restrict A
    let ιA : A → E := Subtype.val
    IsFiniteMeasureOnCompacts ν ∧
    (∀ᵐ y : A ∂(ν.comap ιA), 0 < θ (ιA y) ∧ HasApproximateSurfaceTangent ν (ιA y) (τ y)) ∧
    W = (((ν.withDensity (fun y ↦ (θ y : ℝ≥0∞))).comap ιA).map
      (fun y : A ↦ (ιA y,τ y)))

end LeanGeometry.Ilmanen1995
