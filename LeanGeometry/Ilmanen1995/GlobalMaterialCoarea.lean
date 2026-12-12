module

public import LeanGeometry.Ilmanen1995.PlanarCriticalCoarea
public import LeanGeometry.Ilmanen1995.MaterialChartArea
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Coarea on a material atlas

The countable disjoint material refinement counts each point once. Local
coordinate measures are pushed to the material space, so points on
different sheets remain distinct even when their ambient images coincide.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

/-- Measures carried by a countable measurable cover are determined by their
restrictions to its members. -/
public theorem measure_eq_of_restrict_countable_cover_eq {M : Type*} [MeasurableSpace M]
    (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i)) {μ ν : Measure M}
    (hμ : μ.restrict (⋃ i, U i) = μ) (hν : ν.restrict (⋃ i, U i) = ν)
    (hEq : ∀ i, μ.restrict (U i) = ν.restrict (U i)) : μ = ν := by
  let P := disjointed U
  have hP (i : ℕ) : MeasurableSet (P i) := MeasurableSet.disjointed hU i
  have hPU (i : ℕ) : P i ⊆ U i := disjointed_subset U i
  have hPiece (i : ℕ) : μ.restrict (P i) = ν.restrict (P i) := by
    have h := congrArg (fun m : Measure M ↦ m.restrict (P i)) (hEq i)
    simpa only [Measure.restrict_restrict_of_subset (hPU i)] using h
  calc
    μ = Measure.sum (fun i ↦ μ.restrict (P i)) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed U) hP, iUnion_disjointed, hμ]
    _ = Measure.sum (fun i ↦ ν.restrict (P i)) := congrArg Measure.sum (funext hPiece)
    _ = ν := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed U) hP, iUnion_disjointed, hν]

/-- Transport the planar coarea formula to a material chart, retaining the
planar arclength chart description and concentration on the actual material
fibers. The field `g` is the ambient norm of the scalar gradient in this chart. -/
public theorem exists_lintegral_coarea_material_chart {M E : Type*} [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Plane → M) (hp : Measurable p)
    {V : Set Plane} (hV : IsOpen V)
    (F : M → E) (hF : ContDiffOn ℝ 2 (F ∘ p) V)
    (hImm : ∀ z ∈ V, Injective (fderiv ℝ (F ∘ p) z))
    (f : M → ℝ) (hf : Measurable f) (hfChart : ContDiffOn ℝ 2 (f ∘ p) V)
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ z ∈ V, g (p z) =
      ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ p) frame (f ∘ p) z‖) :
    ∃ (e : ℕ → OpenPartialHomeomorph Plane Plane) (q : ℕ → Plane → Plane)
      (slice : ℝ → Measure Plane),
      (⋃ i, (e i).source) = {z ∈ V | fderiv ℝ (f ∘ p) z ≠ 0} ∧
      (∀ i, Measurable (q i) ∧ EqOn (q i) (e i).symm (e i).target ∧
        EqOn (Prod.fst ∘ e i) (f ∘ p) (e i).source) ∧
      (∀ i u, (slice u).restrict (e i).source =
        (volume.withDensity (fun s ↦ coareaSliceDensity ((F ∘ p) ∘ q i) (e i).target (u, s))).map
          (fun s ↦ q i (u, s))) ∧
      (∀ u, ((slice u).map p).restrict (f ⁻¹' {u}) = (slice u).map p) ∧
      ∀ w : M → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x, w x ∂(slice u).map p) ∧
        (∫⁻ x, w x * g x ∂(volume.withDensity (coareaAreaDensity (F ∘ p) V)).map p) =
          ∫⁻ u : ℝ, ∫⁻ x, w x ∂(slice u).map p := by
  obtain ⟨e, q, slice, hCov, hChart, hArc, _, hSupport, hCoarea⟩ :=
    exists_lintegral_coarea_planar (F ∘ p) hV hF hImm (f ∘ p) hfChart
  have hGlobalSupport (u : ℝ) : ((slice u).map p).restrict (f ⁻¹' {u}) = (slice u).map p := by
    rw [Measure.restrict_map hp (hf (measurableSet_singleton u))]
    congr 1
    exact le_antisymm Measure.restrict_le_self
      ((hSupport u).ge.trans (Measure.restrict_mono inter_subset_right le_rfl))
  refine ⟨e, q, slice, hCov, hChart, hArc, hGlobalSupport, ?_⟩
  intro w hw
  obtain ⟨hMeas, hEq⟩ := hCoarea (w ∘ p) (hw.comp hp)
  have hSlice (u : ℝ) :
      (∫⁻ x, w x ∂(slice u).map p) =
        ∫⁻ z in V ∩ (f ∘ p) ⁻¹' {u}, (w ∘ p) z ∂slice u := by
    rw [hSupport u]
    exact lintegral_map hw hp
  have hArea : ((volume : Measure Plane).withDensity (coareaAreaDensity (F ∘ p) V)).restrict V =
      volume.withDensity (coareaAreaDensity (F ∘ p) V) := by
    have hW := withDensity_indicator (μ := (volume : Measure Plane)) hV.measurableSet
      (fun z ↦ ENNReal.ofReal (Huisken1990.surfaceDensity (F ∘ p) frame z))
    change _ = ((volume : Measure Plane).withDensity (coareaAreaDensity (F ∘ p) V))
    rw [show (volume : Measure Plane).withDensity (coareaAreaDensity (F ∘ p) V) =
      _ from hW, restrict_withDensity hV.measurableSet,
      Measure.restrict_restrict_of_subset Subset.rfl]
  simp_rw [hSlice]
  refine ⟨hMeas, ?_⟩
  calc
    _ = ∫⁻ z, w (p z) * g (p z) ∂volume.withDensity (coareaAreaDensity (F ∘ p) V) :=
      lintegral_map (hw.mul hg) hp
    _ = ∫⁻ z in V, w (p z) * g (p z) ∂volume.withDensity (coareaAreaDensity (F ∘ p) V) := by
      rw [hArea]
    _ = ∫⁻ z in V, (w ∘ p) z * ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ p) frame
        (f ∘ p) z‖ ∂volume.withDensity (coareaAreaDensity (F ∘ p) V) := by
      apply setLIntegral_congr_fun hV.measurableSet
      intro z hz
      exact congrArg (w (p z) * ·) (hGrad z hz)
    _ = _ := hEq

/-- Glue countable local coarea formulas for compatible material measures.
The resulting area and fiber measures are determined by their local
restrictions and concentration on the union of chart domains. -/
public theorem lintegral_coarea_glue_material_measures {M : Type*} [MeasurableSpace M]
    (U : ℕ → Set M) (hU : ∀ i, MeasurableSet (U i))
    (area : ℕ → Measure M) (length : ℕ → ℝ → Measure M)
    (hArea : ∀ i, (area i).restrict (U i) = area i)
    (hLength : ∀ i u, (length i u).restrict (U i) = length i u)
    (hAreaOverlap : ∀ i j, (area i).restrict (U i ∩ U j) = (area j).restrict (U i ∩ U j))
    (hLengthOverlap : ∀ i j u, (length i u).restrict (U i ∩ U j) =
      (length j u).restrict (U i ∩ U j))
    (g : M → ℝ≥0∞) (f : M → ℝ) (hf : Measurable f)
    (hFiber : ∀ i u, (length i u).restrict (f ⁻¹' {u}) = length i u)
    (hCoarea : ∀ i (w : M → ℝ≥0∞), Measurable w →
      Measurable (fun u ↦ ∫⁻ x, w x ∂length i u) ∧
      (∫⁻ x, w x * g x ∂area i) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂length i u) :
    let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
    let slice (u : ℝ) := Measure.sum fun i ↦ (length i u).restrict (disjointed U i)
    (∀ i, μ.restrict (U i) = area i) ∧
      (∀ i u, (slice u).restrict (U i) = length i u) ∧
      (∀ u, (slice u).restrict ((⋃ i, U i) ∩ f ⁻¹' {u}) = slice u) ∧
      ∀ w : M → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
        (∫⁻ x, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  let P := disjointed U
  have hP (i : ℕ) : MeasurableSet (P i) := MeasurableSet.disjointed hU i
  let μ := Measure.sum fun i ↦ (area i).restrict (P i)
  let slice (u : ℝ) := Measure.sum fun i ↦ (length i u).restrict (P i)
  have hArc (i : ℕ) (u : ℝ) : (slice u).restrict (U i) = length i u :=
    sum_restrict_disjointed_restrict_eq_of_overlap U hU (fun j ↦ length j u)
      (fun j ↦ hLength j u) (fun j k ↦ hLengthOverlap j k u) i
  have hSupp (u : ℝ) : (slice u).restrict ((⋃ i, U i) ∩ f ⁻¹' {u}) = slice u := by
    let T := (⋃ i, U i) ∩ f ⁻¹' {u}
    have hT : MeasurableSet T :=
      (MeasurableSet.iUnion hU).inter (hf (measurableSet_singleton u))
    change (Measure.sum _).restrict _ = Measure.sum _
    rw [Measure.restrict_sum _ hT]
    congr 1
    funext i
    have hSubset : P i ⊆ ⋃ j, U j := (disjointed_subset U i).trans (subset_iUnion U i)
    rw [Measure.restrict_restrict hT]
    have hCut : T ∩ P i = P i ∩ f ⁻¹' {u} := by
      ext x
      simp only [T, mem_inter_iff]
      exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨hSubset hx.1, hx.2⟩, hx.1⟩⟩
    rw [hCut, ← Measure.restrict_restrict (hP i), hFiber]
  refine ⟨sum_restrict_disjointed_restrict_eq_of_overlap U hU area hArea hAreaOverlap,
    hArc, hSupp, ?_⟩
  intro w hw
  let v (i : ℕ) := (P i).indicator w
  have hLocal (i : ℕ) := hCoarea i (v i) (hw.indicator (hP i))
  have hPiece (i : ℕ) (u : ℝ) : (∫⁻ x, v i x ∂length i u) = ∫⁻ x in P i, w x ∂length i u :=
    lintegral_indicator (hP i) _
  have hSum (u : ℝ) : (∫⁻ x, w x ∂slice u) = ∑' i, ∫⁻ x, v i x ∂length i u := by
    change (∫⁻ x, w x ∂Measure.sum _) = _
    simp only [lintegral_sum_measure, hPiece]
  refine ⟨?_, ?_⟩
  · change Measurable (fun u ↦ ∫⁻ x, w x ∂slice u)
    simp_rw [hSum]
    exact Measurable.tsum (fun i ↦ (hLocal i).1)
  calc
    (∫⁻ x, w x * g x ∂μ) = ∑' i, ∫⁻ x in P i, w x * g x ∂area i := lintegral_sum_measure _ _
    _ = ∑' i, ∫⁻ x, v i x * g x ∂area i := by
      refine tsum_congr fun i ↦ ?_
      rw [← lintegral_indicator (hP i)]
      exact lintegral_congr fun _ ↦ indicator_mul_left (P i) w g
    _ = ∑' i, ∫⁻ u : ℝ, ∫⁻ x, v i x ∂length i u := tsum_congr fun i ↦ (hLocal i).2
    _ = ∫⁻ u : ℝ, ∑' i, ∫⁻ x, v i x ∂length i u :=
      (lintegral_tsum fun i ↦ (hLocal i).1.aemeasurable).symm
    _ = _ := lintegral_congr fun u ↦ (hSum u).symm

private theorem map_withDensity_indicator_restrict_eq {X M : Type*}
    [MeasurableSpace X] [MeasurableSpace M] (ν : Measure X)
    {p : X → M} (hp : Measurable p) {V : Set X} {U : Set M} (hU : MeasurableSet U)
    (hMap : MapsTo p V U) (d : X → ℝ≥0∞) :
    ((ν.withDensity (V.indicator d)).map p).restrict U = (ν.withDensity (V.indicator d)).map p := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (ν.withDensity (V.indicator d)).map p Uᶜ = 0
  rw [Measure.map_apply hp hU.compl, withDensity_apply _ (hp hU.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (hp hU.compl)] with x hx
  exact indicator_of_notMem (fun hv ↦ hx (hMap hv)) _

/-- Coarea on the union of a material atlas whose charts already use the
slicing function as first coordinate. Area and fiber length are constructed
from the metric densities and agree with the chart measures on every
overlap. The scalar gradient data give their usual area weighting. -/
public theorem lintegral_coarea_regular_material_atlas {M E : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ℕ → OpenPartialHomeomorph M Plane)
    (he : ∀ i j, ContDiffOn ℝ 1 ((e i).symm.trans (e j)) ((e i).symm.trans (e j)).source)
    (p : ℕ → Plane → M) (hp : ∀ i, Measurable (p i))
    (hInv : ∀ i, EqOn (p i) (e i).symm (e i).target)
    (F : M → E) (hF : ∀ i, ContDiffOn ℝ 1 (F ∘ p i) (e i).target)
    (hImm : ∀ i z, z ∈ (e i).target →
      LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ (F ∘ p i) z (frame j)))
    (f : M → ℝ) (hf : Measurable f) (hFirst : ∀ i, EqOn (Prod.fst ∘ e i) f (e i).source)
    (g : M → ℝ≥0∞) (hg : Measurable g)
    (hGrad : ∀ i z, z ∈ (e i).target →
      g (p i z) = ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ p i) frame Prod.fst z‖) :
    let U (i : ℕ) := (e i).source
    let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (e i).target)).map (p i)
    let length (i : ℕ) (u : ℝ) :=
      (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p i) (e i).target (u, s))).map
        (fun s ↦ p i (u, s))
    let μ := Measure.sum fun i ↦ (area i).restrict (disjointed U i)
    let slice (u : ℝ) := Measure.sum fun i ↦ (length i u).restrict (disjointed U i)
    (∀ i, μ.restrict (U i) = area i) ∧
      (∀ i u, (slice u).restrict (U i) = length i u) ∧
      (∀ u, (slice u).restrict ((⋃ i, U i) ∩ f ⁻¹' {u}) = slice u) ∧
      ∀ w : M → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x, w x ∂slice u) ∧
        (∫⁻ x, w x * g x ∂μ) = ∫⁻ u : ℝ, ∫⁻ x, w x ∂slice u := by
  let U (i : ℕ) := (e i).source
  let V (i : ℕ) := (e i).target
  let area (i : ℕ) := (volume.withDensity (coareaAreaDensity (F ∘ p i) (V i))).map (p i)
  let length (i : ℕ) (u : ℝ) :=
    (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p i) (V i) (u, s))).map
      (fun s ↦ p i (u, s))
  have hU (i : ℕ) : MeasurableSet (U i) := (e i).open_source.measurableSet
  have hMap (i : ℕ) : MapsTo (p i) (V i) (U i) := by
    intro z hz
    rw [hInv i hz]
    exact (e i).map_target hz
  have hArea (i : ℕ) : (area i).restrict (U i) = area i :=
    map_withDensity_indicator_restrict_eq volume (hp i) (hU i) (hMap i) _
  have hSliceSupport (i : ℕ) (u : ℝ) {D : Set M} (hD : MeasurableSet D)
      (hInto : ∀ s : ℝ, (u, s) ∈ V i → p i (u, s) ∈ D) :
      (length i u).restrict D = length i u :=
    map_withDensity_indicator_restrict_eq volume (p := fun s : ℝ ↦ p i (u, s))
      ((hp i).comp measurable_prodMk_left) (V := {s | (u, s) ∈ V i})
      hD (fun _ hs ↦ hInto _ hs)
      (fun s ↦ ENNReal.ofReal ‖fderiv ℝ (F ∘ p i) (u, s) (0, 1)‖)
  have hLength (i : ℕ) (u : ℝ) : (length i u).restrict (U i) = length i u :=
    hSliceSupport i u (hU i) (fun _ hz ↦ hMap i hz)
  have hFiber (i : ℕ) (u : ℝ) : (length i u).restrict (f ⁻¹' {u}) = length i u := by
    apply hSliceSupport i u (hf (measurableSet_singleton u))
    intro s hs
    change f (p i (u, s)) = u
    rw [hInv i hs]
    exact (hFirst i ((e i).map_target hs)).symm.trans
      (congrArg Prod.fst ((e i).right_inv hs))
  have hAreaOverlap (i j : ℕ) :
      (area i).restrict (U i ∩ U j) = (area j).restrict (U i ∩ U j) :=
    restrict_area_eq_of_material_chart_overlap (e i) (e j) (he i j)
      (hp i) (hp j) (hInv i) (hInv j) F (hF j)
  have hLengthOverlap (i j : ℕ) (u : ℝ) :
      (length i u).restrict (U i ∩ U j) = (length j u).restrict (U i ∩ U j) :=
    restrict_slice_length_eq_of_material_chart_overlap (e i) (e j) (he i j)
      (hFirst i) (hFirst j) (hp i) (hp j) (hInv i) (hInv j) F (hF i) (hF j) u
  apply lintegral_coarea_glue_material_measures U hU area length hArea hLength
    hAreaOverlap hLengthOverlap g f hf hFiber
  intro i w hw
  have hLocal (u : ℝ) : (∫⁻ x, w x ∂length i u) =
      ∫⁻ s : ℝ, w (p i (u, s)) * coareaSliceDensity (F ∘ p i) (V i) (u, s) := by
    unfold length
    have hPu : Measurable (fun s : ℝ ↦ p i (u, s)) := (hp i).comp measurable_prodMk_left
    refine (lintegral_map hw hPu).trans ?_
    exact (lintegral_withDensity_eq_lintegral_mul _
      ((measurable_coareaSliceDensity (e i).open_target (hF i)).comp measurable_prodMk_left)
      (hw.comp ((hp i).comp measurable_prodMk_left))).trans
        (lintegral_congr fun _ ↦ mul_comm _ _)
  have hLhs : (∫⁻ x, w x * g x ∂area i) =
      ∫⁻ z, w (p i z) * ENNReal.ofReal ‖Huisken1990.chartGradient (F ∘ p i) frame Prod.fst z‖ *
        coareaAreaDensity (F ∘ p i) (V i) z := by
    refine (lintegral_map (hw.mul hg) (hp i)).trans ?_
    refine (lintegral_withDensity_eq_lintegral_mul _
      (measurable_coareaAreaDensity (e i).open_target (hF i)) ((hw.mul hg).comp (hp i))).trans ?_
    apply lintegral_congr
    intro z
    change coareaAreaDensity (F ∘ p i) (V i) z * (w (p i z) * g (p i z)) = _
    rw [mul_comm (coareaAreaDensity (F ∘ p i) (V i) z)]
    by_cases hz : z ∈ V i
    · rw [hGrad i z hz]
    · simp only [coareaAreaDensity, indicator_of_notMem hz, mul_zero]
  simp_rw [hLocal]
  exact ⟨(((hw.comp (hp i)).mul
    (measurable_coareaSliceDensity (e i).open_target (hF i))).lintegral_prod_right'),
    hLhs.trans (lintegral_coarea_regular_chart (F ∘ p i) (V i) (e i).open_target (hF i)
      (hImm i) (w ∘ p i) (hw.comp (hp i)))⟩

end LeanGeometry.Ilmanen1995
