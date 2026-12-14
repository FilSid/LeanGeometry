module

public import LeanGeometry.Ilmanen1995.EmbeddedSheetContact
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Ambient phases of convergent graph sheets

For the local contact argument of Ilmanen (1995), pp. 27–28. Each
sheet has its own horizontal and vertical coordinates. The observation
window need not be a cylinder in either coordinate system. The graphs
and convergence are only used over the projection of the window.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped symmDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] V × ℝ) {U : Set E} {f : V → ℝ}

/-- Horizontal footprint of an ambient observation window. -/
@[expose] public def sheetFootprint (U : Set E) : Set V := Prod.fst '' (e '' U)

/-- The open lower side, within the window of continuity. -/
@[expose] public def lowerSheetPhase (f : V → ℝ) : Set E :=
  {z | (e z).2 < f (e z).1}

private theorem isOpen_sheetFootprint (hU : IsOpen U) : IsOpen (sheetFootprint e U) :=
  isOpenMap_fst _ (e.toHomeomorph.isOpenMap _ hU)

private theorem horizontal_mem {z : E} (hz : z ∈ U) : (e z).1 ∈ sheetFootprint e U :=
  ⟨e z, ⟨z,hz,rfl⟩, rfl⟩

private theorem continuousAt_height (hU : IsOpen U) (hf : ContinuousOn f (sheetFootprint e U))
    {z : E} (hz : z ∈ U) : ContinuousAt (fun w ↦ f (e w).1) z :=
  (hf.continuousAt ((isOpen_sheetFootprint e hU).mem_nhds (horizontal_mem e hz))).comp
    (f := fun w ↦ (e w).1) e.continuous.continuousAt.fst

/-- Openness uses only continuity on the projected window. -/
public theorem isOpen_inter_lowerSheetPhase (hU : IsOpen U)
    (hf : ContinuousOn f (sheetFootprint e U)) : IsOpen (U ∩ lowerSheetPhase e f) := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ hz ↦ inter_mem (hU.mem_nhds hz.1)
    (e.continuous.continuousAt.snd.eventually_lt (continuousAt_height e hU hf hz.1) hz.2)

private theorem closure_lowerSheetPhase_le (hU : IsOpen U)
    (hf : ContinuousOn f (sheetFootprint e U)) {z : E} (hz : z ∈ U)
    (hc : z ∈ closure (lowerSheetPhase e f)) : (e z).2 ≤ f (e z).1 := by
  by_contra! h
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.mp hc {w | f (e w).1 < (e w).2}
    ((continuousAt_height e hU hf hz).eventually_lt e.continuous.continuousAt.snd h)
  exact lt_asymm (show f (e w).1 < (e w).2 from hw) (show (e w).2 < f (e w).1 from hw')

private theorem vertical_tendsto (z : E) :
    Tendsto (fun t ↦ e.symm ((e z).1, t)) (𝓝 (e z).2) (𝓝 z) := by
  have h : Continuous (fun t ↦ e.symm ((e z).1, t)) :=
    e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  simpa only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using h.tendsto (e z).2

/-- All and only the graph points are boundary points inside the
window. The vertical approach stays on the specified material side. -/
public theorem inter_frontier_lowerSheetPhase (hU : IsOpen U)
    (hf : ContinuousOn f (sheetFootprint e U)) :
    U ∩ frontier (lowerSheetPhase e f) = U ∩ {z | (e z).2 = f (e z).1} := by
  ext z
  refine and_congr_right fun hz ↦ ⟨fun hc ↦ ?_, fun he ↦ ?_⟩
  · refine le_antisymm (closure_lowerSheetPhase_le e hU hf hz hc.1) ?_
    by_contra! h
    exact hc.2 (mem_interior_iff_mem_nhds.mpr
      (e.continuous.continuousAt.snd.eventually_lt (continuousAt_height e hU hf hz) h))
  · change (e z).2 = f (e z).1 at he
    refine ⟨mem_closure_of_tendsto ((vertical_tendsto e z).mono_left
      (nhdsWithin_le_nhds (s := Iio (e z).2))) ?_, fun h ↦ (lt_irrefl (e z).2) ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [lowerSheetPhase, mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply, ← he]
        using (show t < (e z).2 from ht)
    · simpa only [lowerSheetPhase, mem_ofPred_eq, ← he] using
        (show z ∈ lowerSheetPhase e f from interior_subset h)

/-- In the observation window the phase is the interior of its closure,
including when the graph also meets the window boundary. -/
public theorem inter_interior_closure_lowerSheetPhase (hU : IsOpen U)
    (hf : ContinuousOn f (sheetFootprint e U)) :
    U ∩ interior (closure (lowerSheetPhase e f)) = U ∩ lowerSheetPhase e f := by
  ext z
  refine and_congr_right fun hz ↦ ⟨fun hi ↦ ?_,fun hz' ↦ ?_⟩
  · have hN := (vertical_tendsto e z).mono_left
      (nhdsWithin_le_nhds (s := Ioi (e z).2))
    obtain ⟨t, hgt, hu, hc⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (hN.eventually (eventually_mem_set.mpr
        (inter_mem (hU.mem_nhds hz) (mem_interior_iff_mem_nhds.mp hi))))).exists
    have hle := closure_lowerSheetPhase_le e hU hf hu hc
    rw [ContinuousLinearEquiv.apply_symm_apply] at hle
    exact lt_of_lt_of_le (show (e z).2 < t from hgt) hle
  · exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_inter_lowerSheetPhase e hU hf).mem_nhds ⟨hz,hz'⟩)
      (inter_subset_right.trans subset_closure))

section Volume

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

private theorem map_frame_ac :
    μ.map e ≪ (Measure.addHaar : Measure V).prod (volume : Measure ℝ) :=
  Measure.absolutelyContinuous_isAddHaarMeasure _ _

/-- Almost everywhere in the window the limit graph has strict
vertical separation from the observation point. -/
public theorem ae_ne_sheet_height (hU : IsOpen U)
    (hf : ContinuousOn f (sheetFootprint e U)) :
    ∀ᵐ z ∂μ, z ∈ U → (e z).2 ≠ f (e z).1 := by
  let B := U ∩ frontier (lowerSheetPhase e f)
  have hB : MeasurableSet (e '' B) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
      (hU.measurableSet.inter isClosed_frontier.measurableSet))
  have hprod : ∀ᵐ q ∂(Measure.addHaar : Measure V).prod (volume : Measure ℝ), q ∉ e '' B := by
    apply (Measure.ae_prod_iff_ae_ae hB.compl).mpr
    refine .of_forall fun x ↦ ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (f x)] with t ht
    rintro ⟨z,hz,he⟩
    rw [show B = _ from inter_frontier_lowerSheetPhase e hU hf] at hz
    have h : (e z).2 = f (e z).1 := hz.2
    rw [he] at h
    exact ht h
  filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable
    ((map_frame_ac e μ).ae_le hprod)] with z hz
  intro hu he
  apply hz
  refine mem_image_of_mem _ (show z ∈ B from ?_)
  rw [show B = _ from inter_frontier_lowerSheetPhase e hU hf]
  exact ⟨hu,he⟩

/-- A.e. convergence of the heights implies convergence in ambient volume
of the actual lower phases. No uniform bound on the heights is needed. -/
public theorem tendsto_lowerSheetPhase_volume {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hU : IsOpen U) (hfin : μ U ≠ ⊤)
    (hf : ContinuousOn f (sheetFootprint e U)) {F : ι → V → ℝ}
    (hF : ∀ k, ContinuousOn (F k) (sheetFootprint e U))
    (hlim : ∀ᵐ x ∂(Measure.addHaar : Measure V).restrict (sheetFootprint e U),
      Tendsto (fun k ↦ F k x) l (𝓝 (f x))) :
    Tendsto (fun k ↦ μ (U ∩ (lowerSheetPhase e f ∆ lowerSheetPhase e (F k)))) l (𝓝 0) := by
  have hbase := (ae_restrict_iff' (isOpen_sheetFootprint e hU).measurableSet).mp hlim
  have hp := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hbase
  have hE := ae_of_ae_map e.continuous.measurable.aemeasurable ((map_frame_ac e μ).ae_le hp)
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator l MeasurableSet.empty _
    hU.measurableSet hfin (.of_forall fun _ ↦ inter_subset_left)
  · filter_upwards [hE,ae_ne_sheet_height e μ hU hf] with z h hz
    by_cases hu : z ∈ U
    · have ht := h (horizontal_mem e hu)
      have he : ∀ᶠ k in l, z ∈ lowerSheetPhase e f ↔ z ∈ lowerSheetPhase e (F k) := by
        rcases (hz hu).lt_or_gt with hlt | hgt
        · exact (ht.eventually (lt_mem_nhds hlt)).mono fun _ hk ↦ iff_of_true hlt hk
        · exact (ht.eventually (gt_mem_nhds hgt)).mono fun _ hk ↦
            iff_of_false (not_lt_of_ge hgt.le) (not_lt_of_ge hk.le)
      filter_upwards [he] with k hk
      simp only [mem_inter_iff, mem_symmDiff, hk, notMem_empty]
      tauto
    · exact .of_forall fun k ↦ by simp [hu]
  · intro k
    rw [inter_symmDiff_distrib_left]
    exact (isOpen_inter_lowerSheetPhase e hU hf).measurableSet.symmDiff
      (isOpen_inter_lowerSheetPhase e hU (hF k)).measurableSet

end Volume

/-- Parametrization of a sheet in ambient space. -/
@[expose] public noncomputable def sheetGraphParam (f : V → ℝ) (x : V) : E :=
  e.symm (x, f x)

private noncomputable def sheetHeightError (f : V → ℝ) (z : E) : ℝ :=
  (e z).2 - f (e z).1

private theorem param_deriv {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    fderiv ℝ (sheetGraphParam e f) x v = e.symm (v, fderiv ℝ f x v) :=
  DFunLike.congr_fun (e.symm.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hf.hasFDerivAt)).fderiv v

private theorem height_deriv {z : E} (hf : DifferentiableAt ℝ f (e z).1) (w : E) :
    fderiv ℝ (sheetHeightError e f) z w = (e w).2 - fderiv ℝ f (e z).1 (e w).1 :=
  DFunLike.congr_fun ((hasFDerivAt_snd.comp z e.hasFDerivAt).sub
    (hf.hasFDerivAt.comp z (hasFDerivAt_fst.comp z e.hasFDerivAt))).fderiv w

private theorem height_deriv_ne {z : E} (hf : DifferentiableAt ℝ f (e z).1) :
    fderiv ℝ (sheetHeightError e f) z ≠ 0 := by
  intro h
  have h' := height_deriv e hf (e.symm (0,1))
  simp [h] at h'

private theorem height_contDiffAt {z : E} (hf : ContDiffAt ℝ 1 f (e z).1) :
    ContDiffAt ℝ 1 (sheetHeightError e f) z :=
  e.contDiff.contDiffAt.snd.sub (hf.comp z (f := fun y ↦ (e y).1) e.contDiff.contDiffAt.fst)

private theorem tangent_range_ker {z : E} (hf : DifferentiableAt ℝ f (e z).1) :
    LinearMap.range (fderiv ℝ (sheetGraphParam e f) (e z).1).toLinearMap =
      LinearMap.ker (fderiv ℝ (sheetHeightError e f) z).toLinearMap := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    change fderiv ℝ (sheetHeightError e f) z (fderiv ℝ (sheetGraphParam e f) (e z).1 v) = 0
    rw [height_deriv e hf, param_deriv e hf, ContinuousLinearEquiv.apply_symm_apply, sub_self]
  · intro h
    change fderiv ℝ (sheetHeightError e f) z w = 0 at h
    rw [height_deriv e hf, sub_eq_zero] at h
    refine ⟨(e w).1, ?_⟩
    change fderiv ℝ (sheetGraphParam e f) (e z).1 (e w).1 = w
    rw [param_deriv e hf, ← h, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

section Contact

variable {W M ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M]
    (d : E ≃L[ℝ] W × ℝ) (μ : Measure E) [μ.IsAddHaarMeasure]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

/-- Limits of disjoint material disks which are graphs in two potentially
different coordinate splittings have equal tangent ranges wherever the
two limiting graphs meet regularly. Only almost-everywhere convergence of
the individual heights is used, with no convergence of derivatives and
no assumed convergence of ambient phases. -/
public theorem tangent_eq_of_embedded_graph_limits
    (hU : IsOpen U) (hconn : IsPreconnected U) (hfin : μ U ≠ ⊤)
    {g : W → ℝ} {F : ι → V → ℝ} {G : ι → W → ℝ}
    (hf : ContinuousOn f (sheetFootprint e U)) (hg : ContinuousOn g (sheetFootprint d U))
    (hF : ∀ k, ContinuousOn (F k) (sheetFootprint e U))
    (hG : ∀ k, ContinuousOn (G k) (sheetFootprint d U))
    (hlimF : ∀ᵐ x ∂(Measure.addHaar : Measure V).restrict (sheetFootprint e U),
      Tendsto (fun k ↦ F k x) l (𝓝 (f x)))
    (hlimG : ∀ᵐ x ∂(Measure.addHaar : Measure W).restrict (sheetFootprint d U),
      Tendsto (fun k ↦ G k x) l (𝓝 (g x)))
    {η : ι → M → E} {a b : ι → Set M}
    (hdisks : ∀ᶠ k in l, Continuous (η k) ∧ Injective (η k) ∧
      IsConnected (a k) ∧ IsConnected (b k) ∧ Disjoint (a k) (b k) ∧
      η k '' a k = U ∩ {z | (e z).2 = F k (e z).1} ∧
      η k '' b k = U ∩ {z | (d z).2 = G k (d z).1})
    {z : E} (hz : z ∈ U)
    (he : (e z).2 = f (e z).1) (hd : (d z).2 = g (d z).1)
    (hfc : ContDiffAt ℝ 1 f (e z).1) (hgc : ContDiffAt ℝ 1 g (d z).1) :
    LinearMap.range (fderiv ℝ (sheetGraphParam e f) (e z).1).toLinearMap =
      LinearMap.range (fderiv ℝ (sheetGraphParam d g) (d z).1).toLinearMap := by
  have hf' := hfc.differentiableAt (by decide)
  have hg' := hgc.differentiableAt (by decide)
  have hP := tendsto_lowerSheetPhase_volume e μ hU hfin hf hF hlimF
  have hQ := tendsto_lowerSheetPhase_volume d μ hU hfin hg hG hlimG
  have hdim : Module.finrank ℝ V + 1 = Module.finrank ℝ E := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hX : DifferentiableAt ℝ (sheetGraphParam e f) (e z).1 :=
    e.symm.differentiableAt.comp _ (differentiableAt_id.prodMk hf')
  have hinj : Injective (fderiv ℝ (sheetGraphParam e f) (e z).1) := by
    intro x y h
    rw [param_deriv e hf', param_deriv e hf'] at h
    exact congrArg Prod.fst (e.symm.injective h)
  have hz' : sheetGraphParam e f (e z).1 = z := by
    rw [sheetGraphParam, ← he, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  rw [tangent_range_ker d hg']
  refine Eq.trans ?_ (congrArg (fun y ↦
    LinearMap.ker (fderiv ℝ (sheetHeightError d g) y).toLinearMap) hz')
  refine tangent_eq_of_embedded_disk_limits μ (φ := sheetHeightError e f)
    (ψ := sheetHeightError d g) hconn (η := η) (a := a) (b := b) ?_ hP hQ hdim ?_
    ?_ ?_ ?_ ?_ ?_ ?_ hX hinj ?_ ?_
  · filter_upwards [hdisks] with k hk
    rw [inter_frontier_lowerSheetPhase e hU (hF k),inter_frontier_lowerSheetPhase d hU (hG k)]
    exact hk
  · rw [hz']
    exact hU.mem_nhds hz
  · exact .of_forall fun _ ↦ sub_neg.symm
  · exact .of_forall fun _ ↦ sub_neg.symm
  · rw [hz']
    exact height_contDiffAt e hfc
  · rw [hz']
    exact height_contDiffAt d hgc
  · rw [hz']
    exact height_deriv_ne e hf'
  · rw [hz']
    exact height_deriv_ne d hg'
  · exact .of_forall fun w ↦ by simp [sheetHeightError,sheetGraphParam]
  · rw [hz', sheetHeightError, hd, sub_self]

end Contact

end LeanGeometry.Ilmanen1995
