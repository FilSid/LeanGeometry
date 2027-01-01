module

import LeanGeometry.Ilmanen1995.BranchIndexPersistence
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenBranchIndexPersistence

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.EmbeddedShrinkerChartAtlas

open Set MeasureTheory Metric Filter Topology

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : EmbeddedShrinkerChartAtlas E) {U : Set A.manifold} {q : E}
    {a L C ε : ℝ} {κ : ℕ}
    (hp : 0 < a)
    (hV : A.HasAnnularDensityIndex q (2*a) L C ε (U ∩ A.immersion ⁻¹' ball q a))
    (hlim : Tendsto (A.regionDensityRatio U q) (𝓝[>] 0) (𝓝 (κ : ℝ))) :
    |(A.regionMeasure U (ball q a)).toReal - κ * Real.pi * a^2| ≤ C * ε^2 * (2*a)^2 := by
  obtain ⟨_,_,_,he,_⟩ :=
    hV.at_index hp (fun x hx ↦ ⟨fun h ↦ h.1,fun h ↦ ⟨h,hx.1⟩⟩) hlim
  rw [A.regionMeasure_apply _ measurableSet_ball]
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he

assert_no_sorry regionMeasure_singleton
assert_no_sorry regionDensityRatio_eventuallyEq
assert_no_sorry region_index_eq
assert_no_sorry HasAnnularDensityIndex.at_index

end LeanGeometryTests.IlmanenBranchIndexPersistence
