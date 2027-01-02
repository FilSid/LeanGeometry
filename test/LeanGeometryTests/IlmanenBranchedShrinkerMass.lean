module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # The mass and normalized pointwise density of the same negative-time slices -/

namespace LeanGeometryTests.BranchedShrinkerMass

open LeanGeometry.Ilmanen1995 Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [TopologicalSpace X] [ChartedSpace ℂ X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν m : ℝ → Measure E} {Q A : Set E} {θ : E → ℝ} {G : ℕ} {H : ℕ → M → E}
    {f : X → E} {y : E} {T d : ℝ} {W : Measure (SurfaceVarifoldPoint E)}
    {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}

example (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hQ : IsDiscrete Q)
    {s : ℝ} (hs : s < 0) :
    ν s = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ≥0∞)) :=
  hc.measure_eq_withDensity_card_fiber h hQ hs

example (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d)
    {s : ℝ} (hs : s < 0) (z : E) (hz : (Real.sqrt (-s))⁻¹ • z ∉ Q) :
    ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}).Finite ∧
      Tendsto (fun r ↦ (ν s).real (ball z r) / (Real.pi * r ^ 2))
        (𝓝[>] 0) (𝓝 (Nat.card ((fun x ↦ Real.sqrt (-s) • f x) ⁻¹' {z}) : ℝ)) :=
  hc.regular_fiber h hs z hz

assert_no_sorry HasBranchedShrinkerCuts.measure_eq_withDensity_card_fiber
assert_no_sorry HasBranchedShrinkerCuts.regular_fiber

end LeanGeometryTests.BranchedShrinkerMass
