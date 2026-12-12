module

public import LeanGeometry.GMT.QValued.DLSComplexSurface
import LeanGeometry.GMT.QValued.DLSApproxDiffLocal
import LeanGeometry.GMT.QValued.DLSTraceBall
import Mathlib.Tactic.Linarith

/-! # Identification of planar traces on almost every circle

At interior Lebesgue points the means over caps tend to the point value.
Disintegration and the intrinsic trace criterion then identify the Sobolev
trace on almost every concentric subdisk with the original function.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal
attribute [local instance] matchingMetric

local notation "X" => (Source 2)

variable {R r : ℝ} {c : X} {Q : ℕ} {E : Type*} [NormedAddCommGroup E]

private theorem cap_ratio {x : X} (hr : 0 < r) (hx : dist x c = r)
    {s : ℝ} (hs : 0 < s) (hst : s < r) :
    0 < volume.real (ball x s ∩ ball c r) ∧
    volume.real (closedBall x s) ≤ 4 * volume.real (ball x s ∩ ball c r) := by
  let a := s / (2*r)
  have ha : 0 < a := by unfold a; positivity
  have he : a * r = s / 2 := by unfold a; field_simp
  have ha' : a < 1 := by unfold a; rw [div_lt_iff₀ (by positivity)]; linarith
  let y := c + (1-a) • (x-c)
  have hy : dist y c = r - s/2 := by
    rw [dist_eq_norm,show y - c = (1-a) • (x-c) from add_sub_cancel_left _ _,
      norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ha'),← dist_eq_norm,hx]
    linarith
  have hy' : dist y x = s/2 := by
    have h : y - x = -a • (x-c) := by
      unfold y
      module
    rw [dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ha,← dist_eq_norm,hx,he]
  have hsub : ball y (s/2) ⊆ ball x s ∩ ball c r := by
    intro z hz
    rw [mem_ball] at hz
    exact ⟨mem_ball.mpr (by linarith [dist_triangle z y x]),
      mem_ball.mpr (by linarith [dist_triangle z y c])⟩
  have hm := measureReal_mono (μ := volume) hsub
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hp : 0 < volume.real (ball y (s/2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume y (by positivity : 0 < s/2)).ne'
      measure_ball_lt_top.ne
  refine ⟨hp.trans_le hm,le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num))⟩
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall volume x hs.le,
    Measure.addHaar_real_closedBall volume y (by positivity : 0 ≤ s/2)]
  simp only [Source,finrank_euclideanSpace_fin]
  exact le_of_eq (by ring)

private theorem cap_average {x : X} (hr : 0 < r) (hx : dist x c = r)
    {u : X → ℝ} (hu : Integrable u volume)
    (h : Tendsto (fun s => ⨍ y in closedBall x s, ‖u y - u x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (dlsInteriorDensity ⟨ball c r,isOpen_ball⟩ x) (𝓝 (u x)) := by
  apply dlsInteriorDensity_tendsto_local (fun _ _ => hu.integrableOn)
  have ht := h.const_mul 4
  rw [mul_zero] at ht
  have h₀ : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ ht
    (Eventually.of_forall fun s => average_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hr)] with s hs hs'
  have hs0 : 0 < s := hs
  obtain ⟨hp,hv⟩ := cap_ratio hr hx hs0 hs'
  have hc : 0 < volume.real (closedBall x s) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hs0).ne' measure_closedBall_lt_top.ne
  have hi : IntegrableOn (fun y => ‖u y - u x‖) (closedBall x s) :=
    (hu.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hi' := setIntegral_mono_set hi (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun z (h : z ∈ ball x s ∩ ball c r) => ball_subset_closedBall h.1)
  simp only [Real.norm_eq_abs] at hi' ⊢
  rw [setAverage_eq,setAverage_eq,smul_eq_mul,smul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hi' (inv_pos.mpr hp).le).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,le_div_iff₀ hc]
  rwa [one_mul]

private theorem scalar_trace_ae {u : X → ℝ} (hu : IntegrableOn u (ball c R)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∀ᵐ x ∂dlsBoundaryMeasure ⟨ball c r,isOpen_ball⟩,
      Tendsto u (dlsInteriorDensity ⟨ball c r,isOpen_ball⟩ x) (𝓝 (u x)) := by
  let v := (ball c R).indicator u
  have hv : Integrable v volume := hu.integrable_indicator measurableSet_ball
  have he : ∀ᵐ x ∂volume.restrict (ball c R), Tendsto
      (fun s => ⨍ y in closedBall x s, ‖v y - v x‖) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae
      (IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hv.locallyIntegrable 1)] with x hx
    refine hx (fun _ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using
      mem_closedBall_self (mul_nonneg zero_le_one (show 0 < s from hs).le)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,dls_ae_angles he] with r hr ht
  apply dls_ae_boundary_of_angles c hr.1
  filter_upwards [ht] with t h
  let x := dlsCirclePoint c r t
  have hx : dist x c = r := dlsCirclePoint_dist _ hr.1.le _
  have hc := cap_average hr.1 hx hv h
  have hu' : v x = u x := indicator_of_mem (mem_ball.mpr (hx.trans_lt hr.2)) _
  rw [hu'] at hc
  apply hc.congr'
  have hb : ball c r ∈ dlsInteriorDensity ⟨ball c r,isOpen_ball⟩ x :=
    ⟨fun _ => 0,fun _ _ => le_rfl,fun _ _ => integrableOn_zero,by
      simp only [average_zero]; exact tendsto_const_nhds,fun _ h _ => h⟩
  filter_upwards [hb] with y hy using indicator_of_mem (ball_subset_ball hr.2.le hy) _

/-- On almost every concentric disk, restriction gives the actual weak trace. -/
theorem dls_ae_planar_trace [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → Sym E Q} (hf : MemMetricSobolev (ball c R) 2 f) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), HasSobolevTrace ⟨ball c r,isOpen_ball⟩ f f := by
  let : IsFiniteMeasure (volume.restrict (ball c R)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : ProperSpace (Sym E Q) := matching_properSpace
  let : Nonempty (Sym E Q) := ⟨Sym.replicate Q 0⟩
  let T := TopologicalSpace.denseSeq (Sym E Q)
  have hT : DenseRange T := TopologicalSpace.denseRange_denseSeq _
  have h (i : ℕ) := scalar_trace_ae ((hf.probe_memLp (T i)).integrable hf.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_all_iff.mpr h] with r hr ht
  rw [← hasSobolevTraceAt_two]
  apply (hasSobolevTraceAt_iff_density (IsDLSLipschitzDomain.ball (n:=1) c r) isBounded_ball
    (hf.mono (ball_subset_ball hr.2.le))).mpr
  filter_upwards [ae_all_iff.mpr ht] with x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨i,hi⟩ := hT.exists_dist_lt (f x) (half_pos hε)
  filter_upwards [(hx i).eventually (gt_mem_nhds hi)] with y hy
  change dist (f y) (T i) < ε/2 at hy
  exact (dist_triangle_right (f y) (f x) (T i)).trans_lt (by simpa using add_lt_add hy hi)

end LeanGeometry.QValued
