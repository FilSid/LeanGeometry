module

public import LeanGeometry.Ilmanen1995.CoareaDensity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.Lindelof

/-! # Scalar coarea across regular product charts

The charts may overlap in the material domain. A countable disjoint refinement
assigns each point and each point of a slice to a single chart. Local coordinate
descriptions of the area and length measures, together with the gradient formula,
then give the coarea equality for the whole covered region.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal

private theorem lintegral_chart_restrict {M Z : Type*} [MeasurableSpace M] [MeasurableSpace Z]
    {μ : Measure M} {ν : Measure Z} {P U : Set M} (hP : MeasurableSet P) (hPU : P ⊆ U)
    {chart : Z → M} (hChart : Measurable chart) {density : Z → ℝ≥0∞}
    (hDensity : Measurable density)
    (hMeasure : μ.restrict U = (ν.withDensity density).map chart)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in P, f x ∂μ) = ∫⁻ z, P.indicator f (chart z) * density z ∂ν := by
  calc
    _ = ∫⁻ x in P, f x ∂μ.restrict U := by rw [Measure.restrict_restrict_of_subset hPU]
    _ = ∫⁻ x, P.indicator f x ∂(ν.withDensity density).map chart := by
      rw [lintegral_indicator hP, hMeasure]
    _ = ∫⁻ z, P.indicator f (chart z) ∂ν.withDensity density :=
      lintegral_map (hf.indicator hP) hChart
    _ = ∫⁻ z, density z * P.indicator f (chart z) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul _ hDensity ((hf.indicator hP).comp hChart)
    _ = _ := lintegral_congr fun _ ↦ mul_comm _ _

/-- Local measures supported on chart images and compatible on each overlap glue
to a measure with the original restriction in every chart. -/
public theorem sum_restrict_disjointed_restrict_eq_of_overlap {X : Type*} [MeasurableSpace X]
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i)) (localMeasure : ℕ → Measure X)
    (hSupported : ∀ i, (localMeasure i).restrict (U i) = localMeasure i)
    (hOverlap : ∀ i j, (localMeasure i).restrict (U i ∩ U j) =
      (localMeasure j).restrict (U i ∩ U j))
    (j : ℕ) :
    (Measure.sum (fun i ↦ (localMeasure i).restrict (disjointed U i))).restrict (U j) =
      localMeasure j := by
  let P := disjointed U
  have hP (i : ℕ) : MeasurableSet (P i) := MeasurableSet.disjointed hU i
  have hCover : (localMeasure j).restrict (⋃ i, P i) = localMeasure j := by
    calc
      _ = ((localMeasure j).restrict (U j)).restrict (⋃ i, P i) :=
        congrArg (fun m : Measure X ↦ m.restrict (⋃ i, P i)) (hSupported j).symm
      _ = _ := by
        rw [Measure.restrict_restrict' (hU j)]
        change (localMeasure j).restrict ((⋃ i, disjointed U i) ∩ U j) = localMeasure j
        rw [iUnion_disjointed, inter_eq_right.mpr (subset_iUnion U j), hSupported j]
  rw [Measure.restrict_sum _ (hU j)]
  calc
    _ = Measure.sum (fun i ↦ (localMeasure j).restrict (P i)) := by
      congr 1
      funext i
      rw [Measure.restrict_restrict (hU j)]
      have hSub : U j ∩ P i ⊆ U i ∩ U j := fun _ hx ↦
        ⟨disjointed_subset U i hx.2, hx.1⟩
      have hEq := congrArg (fun m : Measure X ↦ m.restrict (U j ∩ P i)) (hOverlap i j)
      simp only [Measure.restrict_restrict_of_subset hSub] at hEq
      rw [hEq, inter_comm (U j), ← Measure.restrict_restrict' (hU j), hSupported j]
    _ = (localMeasure j).restrict (⋃ i, P i) := (Measure.restrict_iUnion
      (disjoint_disjointed U) hP).symm
    _ = _ := hCover

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)

/-- Glue the scalar coarea formula on a countable cover by regular product charts.
The local measure hypotheses identify area and slice length by their Gram densities.
The slice formula uses the same chart map with the first coordinate held fixed.
Only the measurable weight and the magnitude of the slicing gradient enter the
integration. Infinite integrals and overlapping charts are allowed. -/
public theorem lintegral_coarea_iUnion_regular_charts (μ : Measure M) (slice : ℝ → Measure M)
    (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i))
    (V : ℕ → Set (ℝ × ℝ)) (hV : ∀ i, IsOpen (V i))
    (chart : ℕ → ℝ × ℝ → M) (hChart : ∀ i, Measurable (chart i))
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ chart i) (V i))
    (hImm : ∀ i z, z ∈ V i →
      LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ (F ∘ chart i) z (frame j)))
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ i z, z ∈ V i → g (chart i z) =
      ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ chart i) frame Prod.fst z‖)
    (hArea : ∀ i, μ.restrict (U i) =
      (volume.withDensity (coareaAreaDensity (F ∘ chart i) (V i))).map (chart i))
    (hLength : ∀ i u, (slice u).restrict (U i) =
      (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ chart i) (V i) (u, s))).map
        (fun s ↦ chart i (u, s)))
    (w : M → ℝ≥0∞) (hw : Measurable w) :
    Measurable (fun u ↦ ∫⁻ x in ⋃ i, U i, w x ∂slice u) ∧
      (∫⁻ x in ⋃ i, U i, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x in ⋃ i, U i, w x ∂slice u := by
  let P := disjointed U
  have hP (i : ℕ) : MeasurableSet (P i) := MeasurableSet.disjointed hU i
  have hPU (i : ℕ) : P i ⊆ U i := disjointed_subset U i
  let v (i : ℕ) := P i |>.indicator w
  have hv (i : ℕ) : Measurable (v i) := hw.indicator (hP i)
  have hLocalArea (i : ℕ) :
      (∫⁻ x in P i, w x * g x ∂μ) =
        ∫⁻ z, v i (chart i z) *
          ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ chart i) frame Prod.fst z‖ *
          coareaAreaDensity (F ∘ chart i) (V i) z := by
    refine (lintegral_chart_restrict (hP i) (hPU i) (hChart i)
      (measurable_coareaAreaDensity (hV i) (hF i)) (hArea i) (hw.mul hg)).trans ?_
    apply lintegral_congr
    intro z
    have hIndicator : (P i).indicator (w * g) (chart i z) = v i (chart i z) * g (chart i z) :=
      indicator_mul_left (P i) w g
    rw [hIndicator]
    by_cases hz : z ∈ V i
    · rw [hGrad i z hz]
    · simp only [coareaAreaDensity, indicator_of_notMem hz, mul_zero]
  have hLocalLength (i : ℕ) (u : ℝ) :
      (∫⁻ x in P i, w x ∂slice u) =
        ∫⁻ s : ℝ, v i (chart i (u, s)) * coareaSliceDensity (F ∘ chart i) (V i) (u, s) :=
    lintegral_chart_restrict (hP i) (hPU i) ((hChart i).comp measurable_prodMk_left)
      ((measurable_coareaSliceDensity (hV i) (hF i)).comp measurable_prodMk_left) (hLength i u) hw
  have hMeas (i : ℕ) : Measurable (fun u ↦ ∫⁻ x in P i, w x ∂slice u) := by
    simp_rw [hLocalLength]
    exact (((hv i).comp (hChart i)).mul
      (measurable_coareaSliceDensity (hV i) (hF i))).lintegral_prod_right'
  have hSlice (u : ℝ) : (∫⁻ x in ⋃ i, U i, w x ∂slice u) = ∑' i, ∫⁻ x in P i, w x ∂slice u := by
    rw [← iUnion_disjointed (f := U), lintegral_iUnion hP (disjoint_disjointed U)]
  refine ⟨?_, ?_⟩
  · simp_rw [hSlice]
    exact Measurable.tsum hMeas
  calc
    (∫⁻ x in ⋃ i, U i, w x * g x ∂μ) = ∑' i, ∫⁻ x in P i, w x * g x ∂μ := by
      rw [← iUnion_disjointed (f := U), lintegral_iUnion hP (disjoint_disjointed U)]
    _ = ∑' i, ∫⁻ u : ℝ, ∫⁻ x in P i, w x ∂slice u := by
      refine tsum_congr fun i ↦ ?_
      refine (hLocalArea i).trans
        ((lintegral_coarea_regular_chart (F ∘ chart i) (V i) (hV i) (hF i)
          (hImm i) (v i ∘ chart i) ((hv i).comp (hChart i))).trans ?_)
      exact lintegral_congr fun u ↦ (hLocalLength i u).symm
    _ = ∫⁻ u : ℝ, ∑' i, ∫⁻ x in P i, w x ∂slice u :=
      (lintegral_tsum fun i ↦ (hMeas i).aemeasurable).symm
    _ = _ := lintegral_congr fun u ↦ (hSlice u).symm

/-- A possibly uncountable open chart cover of a second-countable space admits
a measurable disjoint refinement indexed by a countable selection of its charts. -/
public theorem exists_countable_measurable_partition_of_open_cover
    {ι X : Type*} [Nonempty ι] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) :
    ∃ c : ℕ → ι,
      let P := disjointed (U ∘ c)
      (∀ j, MeasurableSet (P j) ∧ P j ⊆ U (c j)) ∧
        Pairwise (Disjoint on P) ∧ (⋃ j, P j) = ⋃ i, U i := by
  obtain ⟨c, hc⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i))
    |>.indexed_countable_subcover U hU Subset.rfl
  refine ⟨c, fun j ↦ ⟨MeasurableSet.disjointed (fun k ↦ (hU (c k)).measurableSet) j, ?_⟩,
    disjoint_disjointed (U ∘ c), ?_⟩
  · exact disjointed_subset (U ∘ c) j
  · rw [iUnion_disjointed]
    exact (iUnion_subset fun j ↦ subset_iUnion U (c j)).antisymm hc

end LeanGeometry.Ilmanen1995
