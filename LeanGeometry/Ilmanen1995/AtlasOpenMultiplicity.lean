module

public import LeanGeometry.Ilmanen1995.BlowupChartAtlasOverlap
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Multiplicity on open parts of the regular shrinker atlas

In the comparison of ends in Ilmanen (1995), Theorem 1, p. 25, one can
count only those sheets whose preimage lies in a specified open subset of
the parameter surface. These counts are measurable on the whole ambient space.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal

/-- The superlevel set of the count is the projection of the space of
distinct tuples in the open part with prescribed common image. The common
image condition is closed relative to that locally compact space. -/
private theorem measurable_card_inter_fiber_of_continuous
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : X → Y} (hF : Continuous F) (hfin : ∀ y, (F ⁻¹' {y}).Finite)
    {U : Set X} (ho : IsOpen U) :
    Measurable (fun y : Y ↦ Nat.card ↥(U ∩ F ⁻¹' {y})) := by
  apply measurable_of_Ici
  intro k
  let V : Set (Y × (Fin k → X)) := {p | (∀ i, p.2 i ∈ U) ∧
    ∀ i j, i ≠ j → p.2 i ≠ p.2 j}
  let C : Set (Y × (Fin k → X)) := {p | ∀ i, F (p.2 i) = p.1}
  have he (i : Fin k) : Continuous (fun p : Y × (Fin k → X) ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hV : IsOpen V := by
    unfold V
    simp only [ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun i ↦ ho.preimage (he i)).inter ?_
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (he i) (he j)
  have hC : IsClosed C := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hF.comp (he i)) continuous_fst
  have hset : (fun y : Y ↦ Nat.card ↥(U ∩ F ⁻¹' {y})) ⁻¹' Ici k = Prod.fst '' (V ∩ C) := by
    ext y
    let A := U ∩ F ⁻¹' {y}
    let _ : Fintype A := ((hfin y).subset (inter_subset_right (s := U))).fintype
    change k ≤ Nat.card A ↔ _
    conv_lhs =>
      rw [Nat.card_eq_fintype_card, ← Fintype.card_fin k, ← Embedding.nonempty_iff_card_le]
    constructor
    · rintro ⟨g⟩
      exact ⟨(y, fun i ↦ (g i).val),
        ⟨⟨fun i ↦ (g i).property.1, fun _ _ hij heq ↦ hij (g.injective (Subtype.ext heq))⟩,
          fun i ↦ (g i).property.2⟩, rfl⟩
    · rintro ⟨⟨y, g⟩, ⟨⟨hU, hne⟩, hg⟩, rfl⟩
      exact ⟨⟨fun i ↦ ⟨g i, hU i, hg i⟩, fun i j h ↦
        by_contradiction fun hij ↦ hne i j hij (congrArg Subtype.val h)⟩⟩
  let _ : LocallyCompactSpace V := hV.locallyCompactSpace
  obtain ⟨K, hK, hcov⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace V)
  rw [hset, ← hcov, iUnion_inter, image_iUnion]
  exact MeasurableSet.iUnion fun n ↦
    (((hK n).inter_right hC).image continuous_fst).isClosed.measurableSet

namespace UnconditionalShrinkerAtlasData

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : ℕ → ProperImmersedSurfaceSlice M E} {W : Measure (SurfaceVarifoldPoint E)}
    {ν : ℝ → Measure E} {θ : E → ℝ} {Q : Set E}

/-- All fibers of the regular atlas are finite, including the empty
fibers over the concentration set and outside the support. -/
public theorem finite_fiber (D : UnconditionalShrinkerAtlasData M E S W ν θ Q) (z : E) :
    (D.atlas.immersion ⁻¹' {z}).Finite := by
  by_cases hz : z ∈ (ν (-1)).support \ Q
  · exact (D.atlas.fiber_finite_and_card_eq z (D.fiber_finite z hz)).1
  · rw [preimage_singleton_eq_empty.mpr (by rwa [D.range_eq])]
    exact finite_empty

/-- Multiplicity contributed by any open part of the regular atlas is measurable. -/
public theorem measurable_card_open_fiber (D : UnconditionalShrinkerAtlasData M E S W ν θ Q)
    (U : Set D.atlas.manifold) (ho : IsOpen U) :
    Measurable (fun z : E ↦ (Nat.card ↥(U ∩ D.atlas.immersion ⁻¹' {z}) : ℝ≥0∞)) := by
  let _ : LocallyCompactSpace D.atlas.manifold :=
    ChartedSpace.locallyCompactSpace Plane D.atlas.manifold
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp
    (measurable_card_inter_fiber_of_continuous D.atlas.continuous_immersion D.finite_fiber ho)

end UnconditionalShrinkerAtlasData

end LeanGeometry.Ilmanen1995
