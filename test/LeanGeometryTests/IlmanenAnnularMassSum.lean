module

import LeanGeometry.MeanCurvatureFlow.TangentFlow.BranchedShrinker
import Mathlib.Util.AssertNoSorry

/-! # Recovering the mass over a punctured ball from the disjoint end domains -/

namespace LeanGeometryTests.IlmanenAnnularMassSum

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ENNReal

example {Y E : Type*} [MeasurableSpace E] (f : Y → E) (μ : Measure E)
    {n : ℕ} (U : Fin n → Set Y) {V : Set E} (hV : MeasurableSet V)
    (hPair : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : f ⁻¹' V = ⋃ i, U i)
    (hfin : ∀ z, (f ⁻¹' {z}).Finite)
    (hm : ∀ i, Measurable (fun z ↦ (Nat.card ↥(U i ∩ f ⁻¹' {z}) : ℝ≥0∞))) :
    (μ.withDensity (fun z ↦ (Nat.card (f ⁻¹' {z}) : ℝ≥0∞))).restrict V =
      ∑ i, μ.withDensity (fun z ↦ (Nat.card ↥(U i ∩ f ⁻¹' {z}) : ℝ≥0∞)) :=
  sum_withDensity_card_restrict f μ U hV hPair hcover hfin hm

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν m : ℝ → Measure E} {Q A : Set E} {θ : E → ℝ} {y : E} {T d : ℝ}
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {τ : A → SurfacePlane E} {P : ℝ → E → SurfacePlane E}

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hQ : IsDiscrete Q) :
    ν (-1) = (μHE[2] : Measure E).withDensity
      (fun z ↦ (Nat.card (D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞)) :=
  D.mass_eq_withDensity_card_fiber h hQ

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (h : HasIntegralGaussianBlowup m y T ν W A θ τ P d) (hQ : IsDiscrete Q)
    {q : E} {r : ℝ} {n : ℕ} (U : Fin n → Set D.atlas.manifold)
    (hp : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : D.atlas.immersion ⁻¹' (ball q r \ {q}) = ⋃ i, U i)
    (hm : ∀ i, Measurable (fun z ↦ (Nat.card ↥(U i ∩ D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞))) :
    (ν (-1)).restrict (ball q r \ {q}) =
      ∑ i, (μHE[2] : Measure E).withDensity
        (fun z ↦ (Nat.card ↥(U i ∩ D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞)) := by
  rw [D.mass_eq_withDensity_card_fiber h hQ]
  exact sum_withDensity_card_restrict _ _ U
    (measurableSet_ball.diff (measurableSet_singleton _)) hp hcover D.finite_fiber hm

assert_no_sorry sum_withDensity_card_restrict
assert_no_sorry UnconditionalShrinkerAtlasData.mass_eq_withDensity_card_fiber

end LeanGeometryTests.IlmanenAnnularMassSum
