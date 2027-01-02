module

import LeanGeometry.Ilmanen1995.AtlasOpenMultiplicity
import Mathlib.Util.AssertNoSorry

/-! # Counting sheets on arbitrary open parts of the regular shrinker atlas -/

namespace LeanGeometryTests.IlmanenAtlasOpenMultiplicity

open LeanGeometry.Ilmanen1995 MeasureTheory Set
open scoped ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) (z : E) :
    (D.atlas.immersion ⁻¹' {z}).Finite :=
  D.finite_fiber z

example (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (U : Set D.atlas.manifold) (ho : IsOpen U) :
    Measurable (fun z : E ↦ (Nat.card ↥(U ∩ D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞)) :=
  D.measurable_card_open_fiber U ho

assert_no_sorry UnconditionalShrinkerAtlasData.finite_fiber
assert_no_sorry UnconditionalShrinkerAtlasData.measurable_card_open_fiber

end LeanGeometryTests.IlmanenAtlasOpenMultiplicity
