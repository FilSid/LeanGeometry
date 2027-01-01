module

import LeanGeometry.Ilmanen1995.NestedComponentLabels
import Mathlib.Util.AssertNoSorry

/-! # Consistent local counts on concentric cuts -/

namespace LeanGeometryTests.IlmanenNestedComponentLabels
open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set
open LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {p : E} {a b r s : ℝ} {m : ℕ}

example {X : ProperImmersedSurfaceSlice M E} {A B : Fin m → Set M}
    (ha : X.IsComponentLabeling p a r m A) (hb : X.IsComponentLabeling p b s m B)
    (h : X.position ⁻¹' closedBall p s ⊆ X.position ⁻¹' closedBall p r)
    (hi : Bijective (continuous_inclusion h).connectedComponentsMap) :
    ∃ e : Equiv.Perm (Fin m), ∀ j, B j ⊆ A (e j) := by
  obtain ⟨e, he⟩ := ha.exists_matching_perm hb h hi
  exact ⟨e, fun j ↦ (he j).subset.trans inter_subset_left⟩

example [BorelSpace E] [BorelSpace M] {X : ℕ → ProperImmersedSurfaceSlice M E}
    {V W : Fin m → Measure (SurfaceVarifoldPoint E)} {η δ : ℝ}
    (ha : HasEmbeddedComponentSequenceId X p a r η V)
    (hb : HasEmbeddedComponentSequence X p b s δ W)
    (hn : ∀ᶠ i in atTop, ∀ t u, (X i).IsCoveringMaterialCut p a t m →
      (X i).IsCoveringMaterialCut p b u m →
        ∃ f : (X i).position ⁻¹' closedBall p u ⊆ (X i).position ⁻¹' closedBall p t,
          Bijective (continuous_inclusion f).connectedComponentsMap) :
    ∃ e : Equiv.Perm (Fin m), ∀ j, ∀ x ∈ ball p s,
      x ∈ (surfaceVarifoldMass (W j)).support ↔ x ∈ (surfaceVarifoldMass (V (e j))).support := by
  obtain ⟨e, he⟩ := ha.match_nested hb hn
  refine ⟨e, fun j x hx ↦ ?_⟩
  simpa only [mem_inter_iff, hx, and_true] using Set.ext_iff.mp (he j) x

assert_no_sorry IsComponentLabeling.exists_matching_perm
assert_no_sorry HasEmbeddedComponentSequenceId.match_nested

end LeanGeometryTests.IlmanenNestedComponentLabels
