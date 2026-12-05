module

public import LeanGeometry.Ilmanen1995.ChartArea
public import LeanGeometry.Ilmanen1995.GlobalCoarea
public import LeanGeometry.Ilmanen1995.RegularProductCharts
public import LeanGeometry.Ilmanen1995.SliceLength

/-! # Scalar coarea for the regular locus in planar material coordinates

The geometric area is the original Gram measure. The slice measures are
formed from the speed densities of the product charts for the scalar
function, with equality on their material overlaps.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open Huisken1990 (chartGradient contDiffAt_dualTangent)
open scoped ContDiff ENNReal Topology

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem restrict_slice_density_map_eq (F : Plane → E) (V O : Set Plane)
    (p : Plane → Plane) (hp : Measurable p) (hO : MeasurableSet O) (u : ℝ)
    (hMap : ∀ s : ℝ, (u, s) ∈ V → p (u, s) ∈ O) :
    ((volume.withDensity (fun s ↦ coareaSliceDensity F V (u, s))).map (fun s ↦ p (u, s))).restrict O =
      (volume.withDensity (fun s ↦ coareaSliceDensity F V (u, s))).map (fun s ↦ p (u, s)) := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change ((volume.withDensity (fun s ↦ coareaSliceDensity F V (u, s))).map
    (fun s ↦ p (u, s))) Oᶜ = 0
  have hc : Measurable (fun s : ℝ ↦ p (u, s)) := hp.comp measurable_prodMk_left
  rw [Measure.map_apply hc hO.compl, withDensity_apply _ (hc hO.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (hc hO.compl)] with s hs
  exact indicator_of_notMem (fun hv ↦ hs (hMap s hv)) _

/-- Coarea on the regular locus of a scalar function in planar surface
coordinates. The slices carry the arclength measures of their parametrized
charts, and the area measure is the induced Gram measure in the original
coordinates. The slice integral is measurable for every nonnegative measurable
weight. The resulting measures count material sheets, even if their images
in the ambient space coincide. -/
public theorem exists_lintegral_coarea_regular_planar (F : Plane → E) {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hImm : ∀ z ∈ U, Injective (fderiv ℝ F z))
    (f : Plane → ℝ) (hf : ContDiffOn ℝ 1 f U) :
    let R := {z ∈ U | fderiv ℝ f z ≠ 0}
    ∃ (e : ℕ → OpenPartialHomeomorph Plane Plane) (p : ℕ → Plane → Plane)
      (slice : ℝ → Measure Plane),
      (⋃ i, (e i).source) = R ∧
      (∀ i, Measurable (p i) ∧ EqOn (p i) (e i).symm (e i).target ∧
        EqOn (Prod.fst ∘ e i) f (e i).source) ∧
      (∀ i u, (slice u).restrict (e i).source =
        (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p i) (e i).target (u, s))).map
          (fun s ↦ p i (u, s))) ∧
      (∀ u, (slice u).restrict (R ∩ f ⁻¹' {u}) = slice u) ∧
      ∀ w : Plane → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x in R, w x ∂slice u) ∧
        (∫⁻ x in R, w x * ENNReal.ofReal ‖chartGradient F frame f x‖
          ∂volume.withDensity (coareaAreaDensity F U)) = ∫⁻ u : ℝ, ∫⁻ x in R, w x ∂slice u := by
  classical
  let R := {z ∈ U | fderiv ℝ f z ≠ 0}
  let C := {e : OpenPartialHomeomorph Plane Plane |
    e.source ⊆ R ∧ ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
    EqOn (Prod.fst ∘ e) f e.source}
  let eEmpty : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.ofSet ∅ isOpen_empty
  have : Nonempty C := ⟨⟨eEmpty, by
    change (∅ : Set Plane) ⊆ R ∧ ContDiffOn ℝ 1 eEmpty ∅ ∧ ContDiffOn ℝ 1 eEmpty.symm ∅ ∧
      EqOn (Prod.fst ∘ eEmpty) f ∅
    exact ⟨empty_subset _, contDiffOn_empty, contDiffOn_empty, fun _ hx ↦ hx.elim⟩⟩⟩
  have hFull : (⋃ e : C, e.1.source) = R := by
    apply Set.Subset.antisymm (iUnion_subset fun e ↦ e.2.1)
    intro z hz
    obtain ⟨e, hmem, hdom, he, heInv, hfst⟩ := exists_regular_product_chart one_ne_zero hU hf hz.1 hz.2
    exact mem_iUnion.mpr ⟨⟨e, hdom, he, heInv, hfst⟩, hmem⟩
  obtain ⟨c, _, _, hCover⟩ :=
    exists_countable_measurable_partition_of_open_cover (fun e : C ↦ e.1.source)
      (fun e ↦ e.1.open_source)
  let e (i : ℕ) : OpenPartialHomeomorph Plane Plane := (c i).1
  let S (i : ℕ) := (e i).source
  let V (i : ℕ) := (e i).target
  have hAll : (⋃ i, S i) = R := by
    change (⋃ i, disjointed S i) = _ at hCover
    rw [iUnion_disjointed, hFull] at hCover
    exact hCover
  have hS (i : ℕ) : MeasurableSet (S i) := (e i).open_source.measurableSet
  have hR : MeasurableSet R := hAll ▸ MeasurableSet.iUnion hS
  have hSR (i : ℕ) : S i ⊆ R := (c i).2.1
  have hSU (i : ℕ) : S i ⊆ U := fun _ hx ↦ (hSR i hx).1
  have hE (i : ℕ) : ContDiffOn ℝ 1 (e i) (S i) := (c i).2.2.1
  have hEInv (i : ℕ) : ContDiffOn ℝ 1 (e i).symm (V i) := (c i).2.2.2.1
  have hFirst (i : ℕ) : EqOn (Prod.fst ∘ e i) f (S i) := (c i).2.2.2.2
  let p (i : ℕ) : Plane → Plane := (V i).indicator (e i).symm
  have hp (i : ℕ) : Measurable (p i) := by
    change Measurable ((V i).indicator (e i).symm)
    rw [← Set.piecewise_eq_indicator]
    exact (e i).symm.continuousOn.measurable_piecewise continuousOn_const
      (e i).open_target.measurableSet
  have hInv (i : ℕ) : EqOn (p i) (e i).symm (V i) := fun _ hx ↦ indicator_of_mem hx _
  have hC (i : ℕ) : ContDiffOn ℝ 1 (F ∘ p i) (V i) :=
    (((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (hEInv i)
      (fun _ hz ↦ hSU i ((e i).map_target hz))).congr fun _ hz ↦ congrArg F (hInv i hz))
  have hEAt (i : ℕ) {z : Plane} (hz : z ∈ V i) : DifferentiableAt ℝ (e i) ((e i).symm z) :=
    ((hE i).differentiableOn one_ne_zero).differentiableAt
      ((e i).open_source.mem_nhds ((e i).map_target hz))
  have hEInvAt (i : ℕ) {z : Plane} (hz : z ∈ V i) : DifferentiableAt ℝ (e i).symm z :=
    ((hEInv i).differentiableOn one_ne_zero).differentiableAt ((e i).open_target.mem_nhds hz)
  have hChangeF (i : ℕ) {z : Plane} (hz : z ∈ V i) :
      fderiv ℝ (F ∘ p i) z = fderiv ℝ (F ∘ (e i).symm) z := by
    have hEq : F ∘ p i =ᶠ[𝓝 z] F ∘ (e i).symm :=
      ((e i).open_target.eventually_mem hz).mono fun _ hy ↦ congrArg F (hInv i hy)
    exact hEq.fderiv_eq
  have hFDiff (i : ℕ) {z : Plane} (hz : z ∈ V i) : DifferentiableAt ℝ F ((e i).symm z) :=
    (hF.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hSU i ((e i).map_target hz)))
  have hFrame : frame = (⇑(Module.Basis.finTwoProd ℝ)) := by
    funext i
    fin_cases i <;> simp
  have hProductImm (i : ℕ) (z : Plane) (hz : z ∈ V i) :
      LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ (F ∘ p i) z (frame j)) := by
    rw [hChangeF i hz, fderiv_comp z (hFDiff i hz) (hEInvAt i hz), hFrame]
    apply (Module.Basis.finTwoProd ℝ).linearIndependent.map'
    apply LinearMap.ker_eq_bot.mpr
    exact (hImm _ (hSU i ((e i).map_target hz))).comp
      (bijective_fderiv_symm_of_differentiableAt (e i) hz (hEAt i hz) (hEInvAt i hz)).1
  let g : Plane → ℝ≥0∞ := U.indicator (fun z ↦ ENNReal.ofReal ‖chartGradient F frame f z‖)
  have hg : Measurable g := by
    change Measurable (U.indicator _)
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hU.measurableSet
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.norm
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have hFz := (hF z hz).contDiffAt (hU.mem_nhds hz)
    have hfz := (hf z hz).contDiffAt (hU.mem_nhds hz)
    have hTangent (j : Fin 2) :
        ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ F x (frame j)) z :=
      (hFz.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hLinear : LinearIndependent ℝ (fun j : Fin 2 ↦ fderiv ℝ F z (frame j)) := by
      rw [hFrame]
      exact (Module.Basis.finTwoProd ℝ).linearIndependent.map'
        (fderiv ℝ F z).toLinearMap (LinearMap.ker_eq_bot.mpr (hImm z hz))
    have hTerm (i : Fin 2) : ContinuousAt (fun x ↦ fderiv ℝ f x (frame i) •
        Huisken1990.dualTangent (fun j ↦ fderiv ℝ F x (frame j)) i) z :=
      (hfz.continuousAt_fderiv one_ne_zero |>.clm_apply continuousAt_const).smul
        ((contDiffAt_dualTangent hTangent hLinear i).continuousAt)
    change ContinuousAt (fun x ↦ chartGradient F frame f x) z
    simp_rw [chartGradient, Fin.sum_univ_two]
    exact (hTerm 0).add (hTerm 1)
  have hGrad (i : ℕ) (z : Plane) (hz : z ∈ V i) :
      g (p i z) = ENNReal.ofReal ‖chartGradient (F ∘ p i) frame Prod.fst z‖ := by
    have hzU : (e i).symm z ∈ U := hSU i ((e i).map_target hz)
    have hEq := chartGradient_regular_product_chart (e i) (hFirst i) hz
      (hEAt i hz) (hEInvAt i hz) (hFDiff i hz)
      ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)) (hImm _ hzU)
    change U.indicator _ (p i z) = _
    rw [hInv i hz, indicator_of_mem hzU, hFrame]
    apply congrArg (fun v : E ↦ ENNReal.ofReal ‖v‖)
    exact hEq.symm.trans (by simp only [chartGradient, hChangeF i hz])
  let localMeasure (u : ℝ) (i : ℕ) : Measure Plane :=
    (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p i) (V i) (u, s))).map
      (fun s ↦ p i (u, s))
  let slice (u : ℝ) : Measure Plane :=
    Measure.sum fun i ↦ (localMeasure u i).restrict (disjointed S i)
  have hLength (i : ℕ) (u : ℝ) : (slice u).restrict (S i) = localMeasure u i := by
    apply sum_restrict_disjointed_restrict_eq_of_overlap S hS
    · intro j
      exact restrict_slice_density_map_eq _ _ _ _ (hp j) (hS j) u
        (fun _ hz ↦ hInv j hz ▸ (e j).map_target hz)
    · intro j k
      exact restrict_slice_length_eq_of_regular_chart_overlap (e j) (e k) (hEInv j) (hE k)
        (hFirst j) (hFirst k) (hp j) (hp k) (hInv j) (hInv k) F (hC j) (hC k) u
  have hFiber (u : ℝ) : MeasurableSet (R ∩ f ⁻¹' {u}) := by
    have hMF : Measurable (U.indicator f) := by
      rw [← Set.piecewise_eq_indicator]
      exact hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
    have hEq : R ∩ f ⁻¹' {u} = R ∩ (U.indicator f) ⁻¹' {u} := by
      ext z
      by_cases hz : z ∈ R
      · have hzU : z ∈ U := hz.1
        simp only [mem_inter_iff, mem_preimage, hz, indicator_of_mem hzU, true_and]
      · simp only [mem_inter_iff, hz, false_and]
    rw [hEq]
    exact hR.inter (hMF (measurableSet_singleton u))
  have hFiberSupport (u : ℝ) : (slice u).restrict (R ∩ f ⁻¹' {u}) = slice u := by
    change (Measure.sum _).restrict _ = Measure.sum _
    rw [Measure.restrict_sum _ (hFiber u)]
    congr 1
    funext i
    have hLocalFiber : (localMeasure u i).restrict (R ∩ f ⁻¹' {u}) = localMeasure u i := by
      refine restrict_slice_density_map_eq _ _ _ _ (hp i) (hFiber u) u (fun s hs ↦ ?_)
      rw [hInv i hs]
      have hPoint := (e i).map_target hs
      refine ⟨hSR i hPoint, ?_⟩
      exact (hFirst i hPoint).symm.trans (congrArg Prod.fst ((e i).right_inv hs))
    rw [Measure.restrict_comm (hFiber u), hLocalFiber]
  refine ⟨e, p, slice, hAll, (fun i ↦ ⟨hp i, hInv i, hFirst i⟩), hLength, hFiberSupport, ?_⟩
  intro w hw
  have hCoarea := lintegral_coarea_iUnion_regular_charts
    (volume.withDensity (coareaAreaDensity F U)) slice S (fun i ↦ (e i).open_source.measurableSet)
    V (fun i ↦ (e i).open_target) p hp F hC hProductImm g hg hGrad
    (fun i ↦ restrict_coareaAreaDensity_eq_chart F hU (hF.of_le (by norm_num)) (e i)
      (hSU i) (hEInv i) (hp i) (hInv i)) hLength w hw
  rw [hAll] at hCoarea
  refine ⟨hCoarea.1, ?_⟩
  refine (setLIntegral_congr_fun hR (fun x hx ↦ ?_)).trans hCoarea.2
  have hxU : x ∈ U := hx.1
  exact congrArg (w x * ·)
    (indicator_of_mem hxU (fun z : Plane ↦ ENNReal.ofReal ‖chartGradient F frame f z‖)).symm

end LeanGeometry.Ilmanen1995
