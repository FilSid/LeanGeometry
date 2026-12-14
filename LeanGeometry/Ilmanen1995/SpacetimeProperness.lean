module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Properness over a compact time interval

A proper map to space-time puts the pullback of a compactly supported test
function in a single compact subset of the material manifold over the entire
time interval. Properness of each slice alone does not give that property.
-/

open Set MeasureTheory
open scoped ContDiff

namespace LeanGeometry.Ilmanen1995

/-- A proper track over a time window remains proper after restricting the time
coordinate to a relatively closed subset of that window. -/
public theorem isProperMap_spacetime_track_of_relatively_closed
    {T M E : Type*} [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace E]
    {I J : Set T} (hJI : J ⊆ I) (hJ : IsClosed ((Subtype.val : I → T) ⁻¹' J))
    {F : T → M → E} (hF : IsProperMap (fun p : I × M ↦ (p.1, F p.1 p.2))) :
    IsProperMap (fun p : J × M ↦ (p.1, F p.1 p.2)) := by
  let f : J × M → J × E := fun p ↦ (p.1, F p.1 p.2)
  let iM : J × M → I × M := Prod.map (inclusion hJI) id
  let iE : J × E → I × E := Prod.map (inclusion hJI) id
  have hi := Topology.IsClosedEmbedding.inclusion hJI hJ
  have hiM : IsProperMap iM := hi.isProperMap.prodMap isProperMap_id
  have hiE : Topology.IsEmbedding iE := hi.isEmbedding.prodMap .id
  have hcomp : IsProperMap (iE ∘ f) := hF.comp hiM
  exact isProperMap_of_comp_of_inj (hiE.isInducing.continuous_iff.mpr hcomp.continuous)
    hiE.continuous hcomp hiE.injective

/-- The set of material points meeting a compact cylinder at some time is compact. -/
public theorem isCompact_material_cylinder_projection_of_spacetime_proper
    {T M E : Type*} [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} {K : Set E} (hI : IsCompact I) (hK : IsCompact K) :
    IsCompact (Prod.snd '' ((fun p : T × M ↦ (p.1, F p.1 p.2)) ⁻¹' (I ×ˢ K))) :=
  (hF.isCompact_preimage (hI.prod hK)).image continuous_snd

/-- A spacetime-proper family has a common compact material region over each
compact cylinder. -/
public theorem exists_compact_material_set_of_spacetime_proper
    {T M E : Type*} [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} {K : Set E} (hI : IsCompact I) (hK : IsCompact K) :
    ∃ L : Set M, IsCompact L ∧ ∀ t ∈ I, ∀ x, F t x ∈ K → x ∈ L := by
  let P : Set (T × M) := (fun p : T × M ↦ (p.1, F p.1 p.2)) ⁻¹' (I ×ˢ K)
  refine ⟨Prod.snd '' P, isCompact_material_cylinder_projection_of_spacetime_proper hF hI hK, ?_⟩
  intro t ht x hx
  exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩

/-- The full material trace on a fixed sphere in a compact time window is compact. -/
public theorem isCompact_sphere_cut_of_spacetime_proper
    {T M E : Type*} [TopologicalSpace T] [TopologicalSpace M] [PseudoMetricSpace E] [ProperSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} (hI : IsCompact I) (y : E) (R : ℝ) :
    IsCompact {p : T × M | p.1 ∈ I ∧ F p.1 p.2 ∈ Metric.sphere y R} :=
  hF.isCompact_preimage (hI.prod (isCompact_sphere y R))

/-- A continuous material integrand is integrable on the pullback of any compact
spacetime cylinder against a measure that is finite on compact sets. -/
public theorem integrableOn_cylinder_of_spacetime_proper
    {T M E V : Type*} [TopologicalSpace T] [TopologicalSpace M] [TopologicalSpace E]
    [T2Space (T × M)] [MeasurableSpace (T × M)] [BorelSpace (T × M)] [NormedAddCommGroup V]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} {K : Set E} (hI : IsCompact I) (hK : IsCompact K)
    {μ : MeasureTheory.Measure (T × M)} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f : T × M → V} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f {p | p.1 ∈ I ∧ F p.1 p.2 ∈ K} μ :=
  hf.continuousOn.integrableOn_compact (hF.isCompact_preimage (hI.prod hK))

/-- The same local integrability holds over an open ambient ball by restriction
from the enclosing closed ball. -/
public theorem integrableOn_ball_cylinder_of_spacetime_proper
    {T M E V : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [PseudoMetricSpace E] [ProperSpace E] [T2Space (T × M)]
    [MeasurableSpace (T × M)] [BorelSpace (T × M)] [NormedAddCommGroup V]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} (hI : IsCompact I) (y : E) (R : ℝ)
    {μ : MeasureTheory.Measure (T × M)} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f : T × M → V} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f {p | p.1 ∈ I ∧ F p.1 p.2 ∈ Metric.ball y R} μ := by
  refine (integrableOn_cylinder_of_spacetime_proper hF hI (isCompact_closedBall y R) hf).mono_set ?_
  exact fun _ hp ↦ ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩

/-- A continuous material integrand yields an integrable function of time after
integrating each slice over a fixed open ambient ball. -/
public theorem integrableOn_time_integral_ball_of_spacetime_proper
    {T M E : Type*} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [PseudoMetricSpace E] [ProperSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} (hI : IsCompact I) (y : E) (R : ℝ)
    {dt : Measure T} [IsFiniteMeasureOnCompacts dt]
    {ν : Measure M} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {f : T × M → ℝ} (hf : Continuous f) :
    IntegrableOn (fun t ↦ ∫ x in {x | F t x ∈ Metric.ball y R}, f (t, x) ∂ν)
      I dt := by
  let D : Set (T × M) := {p | p.1 ∈ I ∧ F p.1 p.2 ∈ Metric.ball y R}
  have hfield : Continuous (fun p : T × M ↦ F p.1 p.2) :=
    continuous_snd.comp hF.continuous
  have hD : MeasurableSet D :=
    (hI.isClosed.preimage continuous_fst).measurableSet.inter
      ((Metric.isOpen_ball.preimage hfield).measurableSet)
  have hfi : IntegrableOn f D (dt.prod ν) :=
    integrableOn_ball_cylinder_of_spacetime_proper hF hI y R hf
  have hi := (integrable_indicator_iff hD).mpr hfi
  refine hi.integral_prod_left.integrableOn.congr_fun ?_ hI.measurableSet
  intro t ht
  have hslice : Continuous (F t) := hfield.comp (continuous_const.prodMk continuous_id)
  change (∫ x, D.indicator f (t, x) ∂ν) =
    ∫ x in (F t ⁻¹' Metric.ball y R), f (t, x) ∂ν
  rw [← integral_indicator ((Metric.isOpen_ball.preimage hslice).measurableSet)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change D.indicator f (t, x) = (F t ⁻¹' Metric.ball y R).indicator (fun x ↦ f (t, x)) x
  by_cases hx : x ∈ F t ⁻¹' Metric.ball y R
  · have htx : (t, x) ∈ D := ⟨ht, hx⟩
    rw [indicator_of_mem htx, indicator_of_mem hx]
  · have htx : (t, x) ∉ D := fun h ↦ hx h.2
    rw [indicator_of_notMem htx, indicator_of_notMem hx]

/-- The local time integral remains integrable when the slice measure has a
jointly continuous nonnegative density with respect to the material measure. -/
public theorem integrableOn_time_integral_weighted_ball_of_spacetime_proper
    {T M E : Type*} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [PseudoMetricSpace E] [ProperSpace E]
    {F : T → M → E} (hF : IsProperMap (fun p : T × M ↦ (p.1, F p.1 p.2)))
    {I : Set T} (hI : IsCompact I) (y : E) (R : ℝ)
    {dt : Measure T} [IsFiniteMeasureOnCompacts dt]
    {ν : Measure M} [IsFiniteMeasureOnCompacts ν] [SFinite ν]
    {f w : T × M → ℝ} (hf : Continuous f) (hw : Continuous w) (hw₀ : ∀ p, 0 ≤ w p) :
    IntegrableOn (fun t ↦ ∫ x in {x | F t x ∈ Metric.ball y R}, f (t, x)
      ∂ν.withDensity (fun x ↦ ENNReal.ofReal (w (t, x)))) I dt := by
  have hfi := integrableOn_time_integral_ball_of_spacetime_proper
    (dt := dt) (ν := ν) hF hI y R (hw.mul hf)
  refine hfi.congr_fun ?_ hI.measurableSet
  intro t _
  have hsection : Continuous (fun x : M ↦ (t, x)) := continuous_const.prodMk continuous_id
  have hfield : Continuous (fun p : T × M ↦ F p.1 p.2) := continuous_snd.comp hF.continuous
  have hs : MeasurableSet {x | F t x ∈ Metric.ball y R} :=
    (Metric.isOpen_ball.preimage (hfield.comp hsection)).measurableSet
  have hd : Measurable (fun x : M ↦ ENNReal.ofReal (w (t, x))) :=
    (hw.comp hsection).measurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂ν.restrict {x | F t x ∈ Metric.ball y R},
      ENNReal.ofReal (w (t, x)) < ⊤ :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  have heq := setIntegral_withDensity_eq_setIntegral_toReal_smul hd hfin (fun x ↦ f (t, x)) hs
  simpa only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul, Pi.mul_apply] using heq.symm

/-- Slice properness suffices for integrability of a continuous integrand over
one ball for a single time, with a continuous nonnegative material density. -/
public theorem integrableOn_weighted_ball_of_slice_proper
    {M E : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [PseudoMetricSpace E] [ProperSpace E]
    {F : M → E} (hF : IsProperMap F) (y : E) (R : ℝ)
    {ν : Measure M} [IsFiniteMeasureOnCompacts ν]
    {f w : M → ℝ} (hf : Continuous f) (hw : Continuous w) (hw₀ : ∀ p, 0 ≤ w p) :
    IntegrableOn f (F ⁻¹' Metric.ball y R) (ν.withDensity fun x ↦ ENNReal.ofReal (w x)) := by
  let S := F ⁻¹' Metric.ball y R
  have hS : MeasurableSet S := (Metric.isOpen_ball.preimage hF.continuous).measurableSet
  have hK : IsCompact (F ⁻¹' Metric.closedBall y R) :=
    hF.isCompact_preimage (isCompact_closedBall y R)
  have hfi : IntegrableOn (fun x ↦ w x * f x) S ν := by
    refine ((hw.mul hf).continuousOn.integrableOn_compact hK).mono_set ?_
    exact fun _ hx ↦ Metric.ball_subset_closedBall hx
  have hd : Measurable (fun x ↦ ENNReal.ofReal (w x)) := hw.measurable.ennreal_ofReal
  have hfin : ∀ᵐ x ∂ν.restrict S, ENNReal.ofReal (w x) < ⊤ :=
    Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  change Integrable f ((ν.withDensity (fun x ↦ ENNReal.ofReal (w x))).restrict S)
  rw [restrict_withDensity hS, integrable_withDensity_iff_integrable_smul' hd hfin]
  simpa only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul, IntegrableOn] using hfi

/-- A polynomial family with a branch entering a fixed compact cylinder
from unbounded material coordinates near time zero. -/
@[expose] public def escapingSurface (t : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((p.1 * (t * p.1 - 1), t * p.1), p.2)

/-- The family is smooth jointly in time and material coordinates. -/
public theorem contDiff_escapingSurface :
    ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ escapingSurface p.1 p.2) := by
  unfold escapingSurface
  fun_prop

private theorem exists_escapingSurface_leftInverse (t : ℝ) :
    ∃ g : ((ℝ × ℝ) × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ g ∧ Function.LeftInverse g (escapingSurface t) := by
  by_cases ht : t = 0
  · subst t
    refine ⟨fun q ↦ (-q.1.1, q.2), by fun_prop, ?_⟩
    intro p
    simp [escapingSurface]
  · refine ⟨fun q ↦ (q.1.2 / t, q.2), by fun_prop, ?_⟩
    intro p
    simp [escapingSurface, ht]

/-- Every time slice in the polynomial family is proper. -/
public theorem isProperMap_escapingSurface (t : ℝ) : IsProperMap (escapingSurface t) := by
  obtain ⟨g, hg, hleft⟩ := exists_escapingSurface_leftInverse t
  have hf : Continuous (escapingSurface t) := by
    unfold escapingSurface
    fun_prop
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hf, ?_⟩
  intro K hK
  exact (hK.image hg.continuous).of_isClosed_subset (hK.isClosed.preimage hf)
    (fun p hp ↦ ⟨escapingSurface t p, hp, hleft p⟩)

/-- Each time slice has injective spatial differential. -/
public theorem injective_fderiv_escapingSurface (t : ℝ) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (escapingSurface t) p) := by
  obtain ⟨g, hg, hleft⟩ := exists_escapingSurface_leftInverse t
  have hf : DifferentiableAt ℝ (escapingSurface t) p := by
    unfold escapingSurface
    fun_prop
  have hg' : DifferentiableAt ℝ g (escapingSurface t p) :=
    (hg.differentiable (by simp)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp p hf.hasFDerivAt
  have hid : g ∘ escapingSurface t = id := funext hleft
  rw [hid] at hcomp
  have h := hcomp.unique (hasFDerivAt_id p)
  intro x y hxy
  have hx := congrArg (fderiv ℝ g (escapingSurface t p)) hxy
  change (fderiv ℝ g (escapingSurface t p) ∘L fderiv ℝ (escapingSurface t) p) x =
    (fderiv ℝ g (escapingSurface t p) ∘L fderiv ℝ (escapingSurface t) p) y at hx
  simpa only [h, ContinuousLinearMap.id_apply] using hx

/-- Even over the compact time interval from zero to one, the preimage of
the fixed ambient point ((0, 1), 0) is not compact. -/
public theorem not_isCompact_escapingSurface_cylinder_preimage :
    ¬ IsCompact ((fun p : ℝ × (ℝ × ℝ) ↦ (p.1, escapingSurface p.1 p.2)) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ ({((0, 1), 0)} : Set ((ℝ × ℝ) × ℝ)))) := by
  intro h
  obtain ⟨b, hb⟩ := (h.image (continuous_fst.comp continuous_snd)).bddAbove
  let x := max (b + 1) 1
  have hx : 1 ≤ x := le_max_right _ _
  have hpos : 0 < x := zero_lt_one.trans_le hx
  have htx : x⁻¹ * x = 1 := inv_mul_cancel₀ hpos.ne'
  have hxle : x ≤ b := hb ⟨(x⁻¹, (x, 0)), ?_, rfl⟩
  · exact (not_le_of_gt (lt_of_lt_of_le (by linarith : b < b + 1) (le_max_left _ _))) hxle
  · exact ⟨⟨inv_nonneg.mpr hpos.le, (inv_le_one₀ hpos).mpr hx⟩,
      by simp [escapingSurface, htx]⟩

/-- The spacetime track of this jointly smooth, slice-proper family is not proper. -/
public theorem not_isProperMap_escapingSurface_track :
    ¬ IsProperMap (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, escapingSurface p.1 p.2)) := by
  intro h
  exact not_isCompact_escapingSurface_cylinder_preimage
    (h.isCompact_preimage (isCompact_Icc.prod isCompact_singleton))

end LeanGeometry.Ilmanen1995
