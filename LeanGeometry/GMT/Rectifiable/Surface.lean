module

public import LeanGeometry.GMT.Varifold.Surface
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Surface tangents and countable rectifiability

Strong tangency tests every secant. Approximate tangency controls exceptional
area and includes two-sided density bounds. The chart domain has the sup norm.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every sufficiently short secant based at `x` and ending in `A`
lies in the prescribed cone about `P`. This includes all points of
the carrier in the cone estimate, even points of zero singleton mass. -/
@[expose] public def HasStrongSurfaceTangent (A : Set E) (x : E) (P : SurfacePlane E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, z ∈ A → ‖(z-x) - P.val (z-x)‖ ≤ ε * ‖z-x‖

variable [MeasurableSpace E] [BorelSpace E]

local notation "Plane" => ℝ × ℝ

/-- The relative cone characterization of an approximate two-plane, with
positive lower and finite upper two-dimensional density bounds. The measure
is the Hausdorff measure restricted to the set whose tangent is identified. -/
@[expose] public def HasApproximateSurfaceTangent (ν : Measure E) (y : E) (P : SurfacePlane E) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
    c ≤ (ν (Metric.ball y r)).toReal / (Real.pi * r^2) ∧
      (ν (Metric.ball y r)).toReal / (Real.pi * r^2) ≤ C) ∧
  ∀ ε > 0, Tendsto (fun r : ℝ ↦
    ν {z ∈ Metric.ball y r | ε * ‖z-y‖ < ‖surfaceVarifoldNormalPosition (z-y,P)‖} /
      ENNReal.ofReal (Real.pi * r^2)) (𝓝[>] 0) (𝓝 0)

/-- A countably two-rectifiable carrier, expressed via Lipschitz
parametrizations of subsets of the parameter plane. -/
@[expose] public def IsCountablySurfaceRectifiable (A : Set E) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (D : ι → Set Plane) (f : ι → Plane → E) (K : ι → ℝ≥0),
    (∀ i, LipschitzOnWith (K i) (f i) (D i)) ∧ μHE[2] (A \ ⋃ i, f i '' D i) = 0

end LeanGeometry.Ilmanen1995
