module

import LeanGeometry.Ilmanen1995.FilledIndexDensity
import LeanGeometry.Ilmanen1995.AnnularDensityForget
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFilledIndexDensity

open LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

example {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : ℝ → Measure E} {Q : Set E}
    {f : X → E} {q : E} {r : ℝ}
    (hf : IsBranchedShrinkerParametrization ν Q f) (hq : q ∈ Q) (hr : 0 < r)
    (hm : HasAnnularDensityAt (ν (-1)) f q r) :
    letI : ChartedSpace (ℝ × ℝ) X := chartedSpacePlaneOfComplex X
    HasAnnularMassAt (ν (-1)) f q r ∧
    (∃ k : ↥(f ⁻¹' {q}) → ℕ, (∀ x, HasChartIndex f x.val (k x)) ∧
      Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
        (𝓝 ((∑ᶠ x, k x : ℕ) : ℝ))) ∧
    (Tendsto (fun s ↦ (ν (-1)).real (ball q s) / (Real.pi * s^2)) (𝓝[>] 0)
      (𝓝 (Nat.card (f ⁻¹' {q}) : ℝ)) ↔ q ∉ f '' branchLocus f) := by
  have h := hf.annular_indices hq hr hm
  exact ⟨h.density.mass,h.fiber_density.2,h.density_eq_card_iff⟩

assert_no_sorry counted_complex_conformal_area
assert_no_sorry counted_area_eq_chart_integral
assert_no_sorry HasRadialFirstTerm.degree_eq_of_counted_density
assert_no_sorry HasChartIndex.unique
assert_no_sorry HasAnnularDegreesAt.density
assert_no_sorry HasAnnularDegreesAt.fiber_density
assert_no_sorry IsBranchedShrinkerParametrization.finite_fiber
assert_no_sorry IsBranchedShrinkerParametrization.chart_index_of_annulus
assert_no_sorry IsBranchedShrinkerParametrization.annular_indices
assert_no_sorry HasAnnularDegreesAt.density_eq_card_iff

end LeanGeometryTests.IlmanenFilledIndexDensity
