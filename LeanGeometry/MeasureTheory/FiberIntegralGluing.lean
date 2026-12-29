module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Compactness.Lindelof

/-! # Gluing local integration formulas for varying fibers

The fiber spaces may depend on the base point. A Borel partition on the
total space restricts to a partition on every fiber, so the local formulas
give both measurability and the value of the global density.
-/

public section
namespace LeanGeometry

open Function MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Z : Y → Type*} [∀ y, MeasurableSpace (Z y)]

/-- Local formulas for all Borel pieces of each open chart determine the
global pushforward. The normalizing factor may vary over the base. -/
theorem map_eq_withDensity_of_local_fiber_integral [TopologicalSpace X]
    [OpensMeasurableSpace X] [LindelofSpace X] [Nonempty X]
    {μ : Measure X} {ν : Measure Y} {q : X → Y} (hq : Measurable q)
    {j : ∀ y, Z y → X} (hj : ∀ y, Measurable (j y))
    (m : ∀ y, Measure (Z y)) (ρ : ∀ y, Z y → ℝ≥0∞) (c : Y → ℝ≥0∞)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ S ⊆ U, MeasurableSet S →
      let D := fun y ↦ c y * ∫⁻ z, (j y ⁻¹' S).indicator (ρ y) z ∂m y
      AEMeasurable D ν ∧ (μ.restrict S).map q = ν.withDensity D) :
    let D := fun y ↦ c y * ∫⁻ z, ρ y z ∂m y
    AEMeasurable D ν ∧ μ.map q = ν.withDensity D := by
  intro D
  choose U ho hx hu using h
  obtain ⟨k, hk⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hx x⟩)
  let P := disjointed (U ∘ k)
  have hm (i : ℕ) : MeasurableSet (P i) :=
    MeasurableSet.disjointed (fun n ↦ (ho (k n)).measurableSet) i
  have hd : Pairwise (Disjoint on P) := disjoint_disjointed _
  have hc : (⋃ i, P i) = univ := by
    unfold P
    rw [iUnion_disjointed]
    exact univ_subset_iff.mp hk
  let F (i : ℕ) (y : Y) := c y * ∫⁻ z, (j y ⁻¹' P i).indicator (ρ y) z ∂m y
  have hf (i : ℕ) : AEMeasurable (F i) ν ∧ (μ.restrict (P i)).map q = ν.withDensity (F i) :=
    hu (k i) (P i) (disjointed_subset (U ∘ k) i) (hm i)
  have he : D = fun y ↦ ∑' i, F i y := by
    funext y
    have hm' (i : ℕ) : MeasurableSet (j y ⁻¹' P i) := hj y (hm i)
    have hd' : Pairwise (Disjoint on fun i ↦ j y ⁻¹' P i) :=
      fun _ _ hne ↦ (hd hne).preimage _
    dsimp only [D, F]
    simp_rw [lintegral_indicator (hm' _)]
    rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hm' hd', ← preimage_iUnion, hc,
      preimage_univ, Measure.restrict_univ]
  rw [he]
  refine ⟨AEMeasurable.tsum fun i ↦ (hf i).1, ?_⟩
  ext S hS
  rw [Measure.map_apply hq hS, withDensity_apply _ hS,
    lintegral_tsum (fun i ↦ (hf i).1.restrict)]
  have hsum := Measure.restrict_iUnion_apply (μ := μ) hd hm (hq hS)
  rw [hc, Measure.restrict_univ] at hsum
  rw [hsum]
  exact tsum_congr fun i ↦ by
    rw [← Measure.map_apply hq hS, (hf i).2, withDensity_apply _ hS]

end LeanGeometry
