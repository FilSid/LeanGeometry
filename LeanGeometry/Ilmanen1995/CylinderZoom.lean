module

public import LeanGeometry.Ilmanen1995.CylinderEmbedding
public import Mathlib.MeasureTheory.Measure.Support
public import LeanGeometry.Ilmanen1995.FlowFiberGaussian
public import Mathlib.Basic.Real.ENatENNReal
import LeanGeometry.Ilmanen1995.DilatedApproximateTangent
import all LeanGeometry.Ilmanen1995.SlicewiseNativeGeometry
import Mathlib.Analysis.Real.Cardinality

/-! # The negative-time weak blowup of the round shrinking cylinder

The terminal parabolic rescaling about the origin is eventually exact at
every prescribed negative time, for every sequence of vanishing scales.
The limit measures are Hausdorff restrictions, with no axis contribution.
-/

noncomputable section
namespace LeanGeometry.Ilmanen1995.ShrinkingCylinder

open MeasureTheory Set Function Filter Metric Topology
open scoped Manifold ContDiff ENNReal Topology
local notation "P" => ℝ × ℝ
local notation "E" => EuclideanSpace ℝ (Fin 3)


@[expose] public def slices (t : ℝ) : Measure E :=
  (smoothFlowArea flow smooth t).map (fun x ↦ flow (t,x))

@[expose] public def limitMass (s : ℝ) : Measure E :=
  (μHE[2] : Measure E).restrict (cylinder (Real.sqrt (-2*s)))

private theorem fiber {R : ℝ} (hR : 0 < R) (x : M) :
    (slice R) ⁻¹' {slice R x} = {x} := by
  ext y
  exact (injective hR).eq_iff

public theorem slices_eq {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    slices t = (μHE[2] : Measure E).restrict (cylinder (radius t)) := by
  have hR := radius_pos ht.2
  have h := (smoothFlowArea_eq_lintegral_fiber_card flow smooth ht
    (immersion hR) (proper hR)).2.2
  have hcount : (fun z : E ↦ (Nat.card ↥(slice (radius t) ⁻¹' {z}) : ℝ≥0∞)) =
      (cylinder (radius t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext z
    rw [← range_slice hR]
    by_cases hz : z ∈ range (slice (radius t))
    · rw [indicator_of_mem hz]
      obtain ⟨x,rfl⟩ := hz
      simp [fiber hR]
    · rw [indicator_of_notMem hz, preimage_singleton_eq_empty.mpr hz]
      simp
  ext A hA
  rw [slices, Measure.map_apply
      (show Measurable (fun x ↦ flow (t,x)) from (proper hR).continuous.measurable) hA, h A hA]
  change (∫⁻ z in A, (Nat.card ↥(slice (radius t) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) = _
  rw [hcount,lintegral_indicator (closed_cylinder _).measurableSet,lintegral_const,
    Measure.restrict_apply_univ,one_mul,Measure.restrict_apply (closed_cylinder _).measurableSet,
    Measure.restrict_apply hA,inter_comm]

private theorem slices_regular {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (slices t).Regular := by
  have hR := radius_pos ht.2
  obtain ⟨S,_,_,hA,_⟩ := exists_native_proper_slice (slice (radius t))
    ((slice_smooth _).of_le (by simp)) (immersion hR) (proper hR) _
    (smoothFlowArea_spec flow smooth ht)
  let _ : IsFiniteMeasureOnCompacts (slices t) := by
    constructor
    intro K hK
    rw [slices, Measure.map_apply
      (show Measurable (fun x ↦ flow (t,x)) from (proper hR).continuous.measurable) hK.measurableSet, ← hA]
    let _ := S.area_compact_finite
    exact ((isProperMap_iff_isCompact_preimage.mp (proper hR)).2 hK).measure_lt_top
  infer_instance

private theorem dilate_cylinder {a : ℝ} (ha : 0 < a) (R : ℝ) :
    (fun x : E ↦ a • x) '' cylinder R = cylinder (a*R) := by
  ext y
  rw [mem_image_iff_of_inverse (f := fun x : E ↦ a • x)
    (g := fun x : E ↦ a⁻¹ • x) (fun x ↦ inv_smul_smul₀ ha.ne' x) (fun x ↦ smul_inv_smul₀ ha.ne' x)]
  change (a⁻¹ * y 0)^2 + (a⁻¹ * y 1)^2 = R^2 ↔ y 0^2 + y 1^2 = (a*R)^2
  rw [mul_pow,mul_pow,← mul_add,inv_pow,← div_eq_inv_mul,div_eq_iff (by positivity),mul_pow,mul_comm (R^2)]

public theorem zoom {a s : ℝ} (ha : 0 < a) (ht : 1 + a^2 * s ∈ Ico (0:ℝ) 1) :
    parabolicAreaFlowRescale 0 1 a slices s = limitMass s := by
  have he : a⁻¹ * radius (1 + a^2 * s) = Real.sqrt (-2*s) := by
    unfold radius
    rw [show 2 * (1 - (1 + a ^ 2 * s)) = a^2 * (-2*s) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,inv_mul_cancel_left₀ ha.ne']
  rw [parabolicAreaFlowRescale, slices_eq ht, parabolicAreaRescale_zero,
    dilateAreaMeasure_restrict_area (inv_pos.mpr ha) (closed_cylinder _).measurableSet,
    dilate_cylinder (inv_pos.mpr ha),he]
  rfl

public theorem convergence {k : ℕ → ℝ} (hp : ∀ n, 0 < k n)
    (hz : Tendsto k atTop (𝓝 0)) {s : ℝ} (hs : s < 0) :
    (limitMass s).Regular ∧
    (∀ᶠ n in atTop, 1 + k n ^ 2 * s ∈ Ico (0:ℝ) 1) ∧
    VagueMeasureTendsto (fun n ↦ parabolicAreaFlowRescale 0 1 (k n) slices s)
      atTop (limitMass s) := by
  have he : ∀ᶠ n in atTop, 1 + k n ^ 2 * s ∈ Ico (0:ℝ) 1 := by
    filter_upwards [eventually_parabolicTime_mem_Ioo (s := 1) hp hz hs zero_lt_one] with n hn
    rw [sub_self] at hn
    exact Ioo_subset_Ico_self hn
  refine ⟨?_,he, fun f _ _ ↦ tendsto_const_nhds.congr' ?_⟩
  · obtain ⟨n,hn⟩ := he.exists
    let _ := slices_regular hn
    rw [← zoom (hp n) hn]
    exact regular_parabolicAreaRescale 0 (hp n) _
  filter_upwards [he] with n hn
  rw [zoom (hp n) hn]

public theorem blowup : IsWeakAreaBlowupAt (Ico 0 1) slices 0 1 limitMass := by
  let k (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hp : ∀ n, 0 < k n := fun n ↦ by unfold k; positivity
  have hz : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨k, hp, hz, fun s hs ↦ ?_⟩
  obtain ⟨hr,h⟩ := convergence hp hz hs
  let _ := hr
  exact ⟨hr,inferInstance,h⟩

public theorem reference : limitMass (-1) = slices 0 := by
  rw [slices_eq (by norm_num), limitMass, radius]
  norm_num

public theorem normalized_density (x : M) :
    Tendsto (fun r ↦ (limitMass (-1)).real (ball (flow (0,x)) r) / (Real.pi * r^2))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have hR := radius_pos ht.2
  have h := tendsto_normalized_smoothFlowArea_ball flow smooth ht
    (immersion hR) (proper hR) (flow (0,x))
  rw [reference]
  simpa only [slices, flow, fiber hR, Nat.card_unique, Nat.cast_one] using h

public theorem mem_support (x : M) : flow (0,x) ∈ (limitMass (-1)).support := by
  refine (Measure.mem_support_iff_forall _).mpr fun U hU ↦ ?_
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨b,hb,hbr⟩ := (((normalized_density x).eventually (lt_mem_nhds zero_lt_one)).and
    (Ioo_mem_nhdsGT hr)).exists
  apply lt_of_lt_of_le _ (measure_mono ((ball_subset_ball hbr.2.le).trans hs))
  by_contra! hn
  rw [Measure.real, nonpos_iff_eq_zero.mp hn,ENNReal.toReal_zero,zero_div] at hb
  exact lt_irrefl _ hb

public theorem raw_mass_limit (x : M) :
    Tendsto (fun r ↦ limitMass (-1) (ball (flow (0,x)) r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ENNReal.tendsto_ofReal ((normalized_density x).mul ((hr.pow 2).const_mul Real.pi))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  have ht : (0:ℝ) ∈ Ico 0 1 := by norm_num
  let _ := slices_regular ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp := mem_Ioi.mp hr
  rw [div_mul_cancel₀ _ (by positivity), Measure.real, reference,
    ENNReal.ofReal_toReal (measure_ball_lt_top.ne)]

/-- At every discrete exceptional set there are regular support points
where no surjection could give the raw ball mass as a fiber count. -/
public theorem not_raw_multiplicity (Q : Set E) (hQ : IsDiscrete Q)
    {X : Type*} (f : X → E) (hf : (limitMass (-1)).support ⊆ range f) :
    ¬ ∀ z ∈ (limitMass (-1)).support \ Q,
      Tendsto (fun r ↦ limitMass (-1) (ball z r)) (𝓝[>] (0:ℝ))
        (𝓝 ((f ⁻¹' {z}).encard : ℝ≥0∞)) := by
  intro h
  have hcnt : Q.Countable := IsLindelof.of_coe.countable_of_isDiscrete hQ
  let g (u : ℝ) : M := ⟨(1,u),by change (1,u) ≠ (0 : P); simp⟩
  have hi : Injective g := fun _ _ he ↦ congrArg (fun x : M ↦ x.val.2) he
  apply not_countable_univ (α := ℝ)
  have ht : 0 < radius 0 := radius_pos zero_lt_one
  refine (hcnt.preimage ((injective ht).comp hi)).mono ?_
  intro u _
  by_contra hn
  obtain ⟨x,hx⟩ := hf (mem_support (g u))
  have he := tendsto_nhds_unique (h _ ⟨mem_support (g u),hn⟩) (raw_mass_limit (g u))
  exact encard_ne_zero_of_mem (s := f ⁻¹' {flow (0,g u)}) (a := x) hx (ENat.toENNReal_eq_zero.mp he)

end LeanGeometry.Ilmanen1995.ShrinkingCylinder
