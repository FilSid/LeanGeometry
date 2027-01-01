module

public import LeanGeometry.Ilmanen1995.ChartAreaIdentity
public import LeanGeometry.Ilmanen1995.BranchDensity

/-! # Equality of the annular index and the conformal degree

The counted area limit on an end determines the first nonzero
homogeneous degree of a conformal filling chart. The order of
vanishing of its derivative is one less.
-/

namespace LeanGeometry.Ilmanen1995

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : X → E} {G : ℂ → E} {q : E} {n κ : ℕ} {c : ℝ}

/-- Use equality of the actual material fibres on arbitrarily small
punctured balls to identify the index, without a global chart assumption. -/
public theorem HasRadialFirstTerm.degree_eq_of_counted_density (h : HasRadialFirstTerm G n c)
    (hcount : ∀ᶠ R in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y ∈ ball q s \ {q},
      Nat.card ↥(g ⁻¹' {y}) = Nat.card ↥(ball (0:ℂ) R ∩ G ⁻¹' {y-q}) ∧
      (ball (0:ℂ) R ∩ G ⁻¹' {y-q}).Finite)
    (hκ : Tendsto (fun s ↦
      ((μHE[2] : Measure E).withDensity (fun z ↦ (Nat.card ↥(g ⁻¹' {z}) : ℝ≥0∞))).real
        (ball q s) / (Real.pi * s^2)) (𝓝[>] 0) (𝓝 (κ : ℝ))) : n + 1 = κ := by
  refine h.degree_eq_of_density (m := fun s ↦
    ((μHE[2] : Measure E).withDensity (fun z ↦ (Nat.card ↥(g ⁻¹' {z}) : ℝ≥0∞))).real
      (ball q s)) ?_ hκ
  filter_upwards [h.eventually_chart_regular,hcount] with R hr hc
  filter_upwards [hc] with s hs
  exact counted_area_eq_chart_integral h.center hr.1 hr.2 hs

end LeanGeometry.Ilmanen1995
