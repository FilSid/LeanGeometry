module

import all LeanGeometry.Ilmanen1995.SurfaceHeightCutoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mass and density of a weighted disk by one-dimensional integration -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

private theorem integrate_weight {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioo (0:ℝ) 1 ∩ Ioi a, 2*(1-t)) = profile a := by
  have he : Ioo (0:ℝ) 1 ∩ Ioi a = Ioo a 1 := by
    ext x
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨ha.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [he]
  rcases le_total 1 a with h|h
  · rw [Ioo_eq_empty_of_le h,setIntegral_empty,profile_zero h]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1:ℝ))
      (g := fun t ↦ t) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul,
    profile,max_eq_right (sub_nonneg.mpr h)]
  ring

private theorem integrate_model (b : ℝ) :
    (∫ t in Ioo (0:ℝ) 1, 2*(1-t)*(b*t)) = b/3 := by
  have he (t : ℝ) : 2*(1-t)*(b*t) = (2*b) * (t-t^2) := by ring
  simp_rw [he]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f := fun t : ℝ ↦ t) (g := fun t ↦ t^2) (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
    integral_id,integral_pow]
  norm_num
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem lt_radius {y x : E} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ‖x-y‖^2/r^2 < t ↔ x ∈ Metric.ball y (r * Real.sqrt t) := by
  rw [Metric.mem_ball, dist_eq_norm,div_lt_iff₀ (by positivity),
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ r * Real.sqrt t),mul_pow,
    Real.sq_sqrt ht.le,mul_comm t]

private theorem radius_range {r t : ℝ} (hr : 0 < r) (ht : t ∈ Ioo (0:ℝ) 1) :
    r * Real.sqrt t ∈ Ioc (0:ℝ) r := by
  refine ⟨mul_pos hr (Real.sqrt_pos.mpr ht.1),mul_le_of_le_one_right hr.le ?_⟩
  exact Real.sqrt_le_one.mpr ht.2.le

private theorem cutoff_integral (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (y : E) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t ↦ 2*(1-t)*μ.real (Metric.ball y (r * Real.sqrt t))) (Ioo (0:ℝ) 1) ∧
    (∫ x, surfaceHeightCutoff y r x ∂μ) =
      ∫ t in Ioo (0:ℝ) 1, 2*(1-t)*μ.real (Metric.ball y (r * Real.sqrt t)) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 1)
  let η := μ.restrict (Metric.ball y r)
  let Q (x : E) := ‖x-y‖^2/r^2
  let C : Set (ℝ × E) := {z | Q z.2 < z.1}
  let K (t : ℝ) (x : E) := C.indicator (fun z ↦ 2*(1-z.1)) (t,x)
  have : IsFiniteMeasure η := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hφ : Integrable (fun t ↦ 2*(1-t)) ν :=
    ((show Continuous (fun t : ℝ ↦ 2*(1-t)) by fun_prop).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hC : MeasurableSet C := measurableSet_lt
    ((contDiff_ratio y r).continuous.measurable.comp measurable_snd) measurable_fst
  have hi : Integrable (uncurry K) (ν.prod η) := by
    change Integrable (C.indicator (fun z ↦ 2*(1-z.1))) (ν.prod η)
    simpa only [smul_eq_mul,mul_one] using
      (hφ.smul_prod (integrable_const (μ := η) (1:ℝ))).indicator hC
  have hLeft (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      (∫ x, K t x ∂η) = 2*(1-t)*μ.real (Metric.ball y (r * Real.sqrt t)) := by
    let S := Metric.ball y (r * Real.sqrt t)
    have hSub : S ⊆ Metric.ball y r := Metric.ball_subset_ball (radius_range hr ht).2
    have hK : K t = S.indicator (fun _ ↦ 2*(1-t)) := by
      funext x
      have he : (t,x) ∈ C ↔ x ∈ S := lt_radius hr ht.1
      by_cases hx : x ∈ S
      · simp only [K,indicator_of_mem (he.mpr hx),indicator_of_mem hx]
      · simp only [K,indicator_of_notMem (mt he.mp hx),indicator_of_notMem hx]
    rw [hK,integral_indicator Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hSub,setIntegral_const,smul_eq_mul,mul_comm]
  have hRight (x : E) : (∫ t, K t x ∂ν) = surfaceHeightCutoff y r x := by
    have hK : (fun t ↦ K t x) = (Ioi (Q x)).indicator (fun t ↦ 2*(1-t)) := by
      funext t
      by_cases ht : t ∈ Ioi (Q x)
      · simp only [K,indicator_of_mem (show (t,x) ∈ C from ht),indicator_of_mem ht]
      · simp only [K,indicator_of_notMem (show (t,x) ∉ C from ht),indicator_of_notMem ht]
    rw [hK,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,integrate_weight (by unfold Q; positivity : 0 ≤ Q x)]
    rfl
  have hEq : (fun t ↦ ∫ x, K t x ∂η) =ᵐ[ν]
      fun t ↦ 2*(1-t)*μ.real (Metric.ball y (r * Real.sqrt t)) :=
    (ae_restrict_mem measurableSet_Ioo).mono hLeft
  refine ⟨hi.integral_prod_left.congr hEq,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x h ↦ cutoff_zero (y := y) hr h)]
  calc
    _ = ∫ x, (∫ t, K t x ∂ν) ∂η := integral_congr_ae (Eventually.of_forall fun x ↦ (hRight x).symm)
    _ = ∫ t, (∫ x, K t x ∂η) ∂ν := (integral_integral_swap hi).symm
    _ = _ := integral_congr_ae hEq

private theorem model_integrable (b : ℝ) :
    IntegrableOn (fun t ↦ 2*(1-t)*(b*t)) (Ioo (0:ℝ) 1) :=
  ((show Continuous (fun t : ℝ ↦ 2*(1-t)*(b*t)) by fun_prop).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

private theorem cutoff_mass_le {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {y : E} {r D : ℝ} (hr : 0 < r)
    (hd : ∀ s ∈ Ioc (0:ℝ) r, μ.real (Metric.ball y s) ≤ D*s^2) :
    (∫ x, surfaceHeightCutoff y r x ∂μ) ≤ D*r^2/3 := by
  obtain ⟨hi,he⟩ := cutoff_integral μ y hr
  rw [he,← integrate_model (D*r^2)]
  apply integral_mono_ae hi (model_integrable _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := hd _ (radius_range hr ht)
  rw [mul_pow,Real.sq_sqrt ht.1.le,← mul_assoc] at h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2.le))

private theorem le_cutoff_mass {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {y : E} {r d : ℝ} (hr : 0 < r)
    (hd : ∀ s ∈ Ioc (0:ℝ) r, d*s^2 ≤ μ.real (Metric.ball y s)) :
    d*r^2/3 ≤ ∫ x, surfaceHeightCutoff y r x ∂μ := by
  obtain ⟨hi,he⟩ := cutoff_integral μ y hr
  rw [he,← integrate_model (d*r^2)]
  apply integral_mono_ae (model_integrable _) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h := hd _ (radius_range hr ht)
  rw [mul_pow,Real.sq_sqrt ht.1.le,← mul_assoc] at h
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2.le))

private theorem tendsto_mass {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {y : E} {d : ℝ}
    (hd : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball y s) / s^2) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun r : ℝ ↦ (∫ x, surfaceHeightCutoff y r x ∂μ)/r^2) (𝓝[>] 0) (𝓝 (d/3)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · obtain ⟨c,h1,h2⟩ := exists_between ((lt_div_iff₀ (by norm_num : (0:ℝ)<3)).mp hb)
    obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd.eventually_const_lt h2)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    apply (lt_div_iff₀ (sq_pos_of_pos hr.1)).mpr
    refine lt_of_lt_of_le ?_ (le_cutoff_mass hr.1 (d := c) fun s hs ↦
      ((lt_div_iff₀ (sq_pos_of_pos hs.1)).mp (he ⟨hs.1,hs.2.trans_lt hr.2⟩)).le)
    linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hr.1)]
  · obtain ⟨c,h1,h2⟩ := exists_between ((div_lt_iff₀ (by norm_num : (0:ℝ)<3)).mp hb)
    obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd.eventually_lt_const h1)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    apply (div_lt_iff₀ (sq_pos_of_pos hr.1)).mpr
    refine lt_of_le_of_lt (cutoff_mass_le hr.1 (D := c) fun s hs ↦
      ((div_lt_iff₀ (sq_pos_of_pos hs.1)).mp (he ⟨hs.1,hs.2.trans_lt hr.2⟩)).le) ?_
    linarith only [mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hr.1)]

private theorem tendsto_height {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {y : E} {d : ℝ}
    (hd : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball y s) / s^2) (𝓝[>] 0) (𝓝 d))
    {u : E → ℝ} (hu : Continuous u) :
    Tendsto (fun r : ℝ ↦ (∫ x, surfaceHeightCutoff y r x * u x ∂μ)/r^2)
      (𝓝[>] 0) (𝓝 (d/3 * u y)) := by
  have ht := tendsto_mass hd
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ x, surfaceHeightCutoff y r x ∂μ)/r^2 * (u y - ε) ≤
        (∫ x, surfaceHeightCutoff y r x * u x ∂μ)/r^2 ∧
      (∫ x, surfaceHeightCutoff y r x * u x ∂μ)/r^2 ≤
        (∫ x, surfaceHeightCutoff y r x ∂μ)/r^2 * (u y + ε) := by
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hu.continuousAt (x := y)) ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hi := cutoff_integ μ y hr.1
    have hj := cutoff_integ_mul μ hu y hr.1
    have hs (x : E) :
        surfaceHeightCutoff y r x * (u y - ε) ≤ surfaceHeightCutoff y r x * u x ∧
        surfaceHeightCutoff y r x * u x ≤ surfaceHeightCutoff y r x * (u y + ε) := by
      by_cases hx : x ∈ Metric.ball y r
      · have h := hδ' ((Metric.mem_ball.mp hx).trans hr.2)
        rw [Real.dist_eq,abs_lt] at h
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) (cutoff_bound y x r).1,
          mul_le_mul_of_nonneg_left (by linarith) (cutoff_bound y x r).1⟩
      simp [cutoff_zero hr.1 hx]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← integral_mul_const,← integral_mul_const]
    exact ⟨div_le_div_of_nonneg_right (integral_mono (hi.mul_const _) hj (fun x ↦ (hs x).1))
      (sq_nonneg _),div_le_div_of_nonneg_right (integral_mono hj (hi.mul_const _)
        (fun x ↦ (hs x).2)) (sq_nonneg _)⟩
  have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_,fun b hb ↦ ?_⟩
  · obtain ⟨ε,hε,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (((hz.const_sub (u y)).const_mul (d/3)).eventually_const_lt
        (by rwa [sub_zero] : b < d/3 * (u y-0)))).exists
    filter_upwards [hsmall ε hε,(ht.mul_const (u y-ε)).eventually_const_lt hb'] with r hr hr'
    exact hr'.trans_le hr.1
  · obtain ⟨ε,hε,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (((hz.const_add (u y)).const_mul (d/3)).eventually_lt_const
        (by rwa [add_zero] : d/3 * (u y+0) < b))).exists
    filter_upwards [hsmall ε hε,(ht.mul_const (u y+ε)).eventually_lt_const hb'] with r hr hr'
    exact hr.2.trans_lt hr'

end SurfaceHeight

end LeanGeometry.Ilmanen1995
