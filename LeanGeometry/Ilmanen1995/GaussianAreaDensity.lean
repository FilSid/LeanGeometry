module

public import LeanGeometry.Ilmanen1995.GaussianVagueLimit
import all LeanGeometry.Ilmanen1995.GaussianAreaRatio
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From full area density to Gaussian density at a point -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def normalLayer (μ : Measure E) (x : E) (r u : ℝ) :=
  ENNReal.ofReal (4*Real.pi*r^2)⁻¹ *
    μ {z | u < Real.exp (-‖z-x‖^2 / (4*r^2))}

omit [BorelSpace E] in
private theorem normalLayer_measurable (μ : Measure E) (x : E) (r : ℝ) :
    Measurable (normalLayer μ x r) := by
  have h : Antitone (normalLayer μ x r) := fun _ _ h ↦
    mul_le_mul_right (measure_mono (fun _ hh ↦ h.trans_lt hh)) _
  exact h.measurable

private theorem surfaceGaussianMass_layer (μ : Measure E) (x : E)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    surfaceGaussianMass μ x (t+r^2) t = (∫⁻ u in Ioc 0 1, normalLayer μ x r u).toReal := by
  let f (z : E) := Real.exp (-‖z-x‖^2 / (4*r^2))
  have hm : Measurable f := by unfold f; fun_prop
  have hc : Continuous (fun z ↦ backwardGaussian 2 (t+r^2) (z-x) t) := by
    unfold backwardGaussian
    fun_prop
  rw [surfaceGaussianMass,integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun z ↦ (backwardGaussian_pos _ (lt_add_of_pos_right t (sq_pos_of_pos hr)) _).le)
    hc.aestronglyMeasurable]
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  simp only [backwardGaussian,hdim,Real.rpow_neg_one,add_sub_cancel_left]
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ (4*Real.pi*r^2)⁻¹ by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_eq_lintegral_meas_lt μ (f := f)
      (.of_forall fun _ ↦ (Real.exp_pos _).le) hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have he : ∀ u ∈ Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (normalLayer μ x r) u =
      normalLayer μ x r u := by
    intro u hu
    by_cases h : u ≤ 1
    · exact indicator_of_mem (show u ∈ Ioc 0 1 from ⟨hu,h⟩) _
    rw [indicator_of_notMem (fun hm : u ∈ Ioc 0 1 ↦ h hm.2)]
    have hzero : {z | u < f z} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦
      h (le_of_lt (lt_of_lt_of_le hz (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))))
    unfold normalLayer
    rw [show {z | u < Real.exp (-‖z-x‖^2 / (4*r^2))} = _ from hzero,measure_empty,mul_zero]
  have hi := setLIntegral_congr_fun (μ := (volume : Measure ℝ)) measurableSet_Ioi he
  rw [setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ hu ↦ hu.1)] at hi
  exact hi.symm

omit [BorelSpace E] in
private theorem normalLayer_ball (μ : Measure E) (x : E) {r u : ℝ} (hr : 0 < r)
    (hu : u ∈ Ioo (0:ℝ) 1) :
    let R := r * Real.sqrt (4 * -Real.log u)
    normalLayer μ x r u = ENNReal.ofReal (4*Real.pi*r^2)⁻¹ * μ (Metric.ball x R) := by
  intro R
  have hlog := Real.log_neg hu.1 hu.2
  have hp : 0 < R := mul_pos hr (Real.sqrt_pos.mpr (by linarith))
  have hs : R^2 = r^2 * (4 * -Real.log u) := by
    rw [show R = _ from rfl,mul_pow,Real.sq_sqrt (by linarith)]
  unfold normalLayer
  congr 2
  ext z
  rw [mem_ofPred_eq,Metric.mem_ball,dist_eq_norm,← Real.log_lt_iff_lt_exp hu.1,
    lt_div_iff₀ (by positivity : 0 < 4*r^2),← sq_lt_sq₀ (norm_nonneg _) hp.le,hs]
  constructor <;> intro h <;> linarith

omit [BorelSpace E] in
private theorem normalLayer_tendsto (μ : Measure E) (x : E)
    {θ : ℝ} (hθ : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball x s)/(Real.pi*s^2))
      (𝓝[>] 0) (𝓝 θ))
    (hfin : ∀ s > 0, μ (Metric.ball x s) ≠ ⊤)
    {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun r ↦ normalLayer μ x r u) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal θ * ENNReal.ofReal (-Real.log u))) := by
  let b := Real.sqrt (4 * -Real.log u)
  have hp := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hl : Tendsto (fun r ↦ r*b) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [zero_mul] using ((show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const b)
    · exact (eventually_mem_nhdsWithin).mono fun _ h ↦ mul_pos h hb
  rw [← ENNReal.ofReal_mul' hp.le]
  refine (ENNReal.tendsto_ofReal ((hθ.comp hl).mul_const _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [normalLayer_ball μ x hr' hu,
    ← ofReal_measureReal (hfin (r*b) (mul_pos hr' hb)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [Function.comp_apply]
  rw [mul_pow,show b^2 = 4 * -Real.log u by exact Real.sq_sqrt (by positivity)]
  field_simp [(Real.log_neg hu.1 hu.2).ne]

/-- The ordinary full-radius area density equals the infinitesimal
Gaussian density, with no hypothesis of a unique tangent cone. -/
public theorem tendsto_surfaceGaussianMass_of_area_density (μ : Measure E) (x : E) (t : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hArea : ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r^2))
    {θ : ℝ} (hθ : Tendsto (fun s : ℝ ↦ μ.real (Metric.ball x s)/(Real.pi*s^2))
      (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun r : ℝ ↦ surfaceGaussianMass μ x (t+r^2) t) (𝓝[>] 0) (𝓝 θ) := by
  let P (a u : ℝ) := ENNReal.ofReal a * ENNReal.ofReal (-Real.log u)
  have hI (a : ℝ) : (∫⁻ u in Ioc 0 1, P a u) = ENNReal.ofReal a := by
    unfold P
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_neg_log_Ioc,mul_one]
  have hmem : ∀ᵐ u ∂(volume.restrict (Ioc (0:ℝ) 1)), u ∈ Ioo (0:ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hfin (r : ℝ) (hr : 0 < r) := ((hArea _ hr).trans_lt ENNReal.ofReal_lt_top).ne
  have hl : Tendsto (fun r ↦ ∫⁻ u in Ioc 0 1, normalLayer μ x r u) (𝓝[>] 0)
      (𝓝 (∫⁻ u in Ioc 0 1, P θ u)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (P (C/Real.pi))
      (.of_forall (normalLayer_measurable μ x)) ?_ (by rw [hI]; exact ENNReal.ofReal_ne_top)
      (hmem.mono fun _ hu ↦ normalLayer_tendsto μ x hθ hfin hu)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    filter_upwards [hmem] with u hu
    have hp := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    rw [normalLayer_ball μ x hr' hu]
    refine (mul_le_mul_right (hArea _ (mul_pos hr' (Real.sqrt_pos.mpr (by positivity)))) _).trans_eq ?_
    unfold P
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity : 0 ≤ C/Real.pi),
      mul_pow,Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [hI] at hl
  have hp : 0 ≤ θ := ge_of_tendsto hθ (.of_forall fun _ ↦ div_nonneg measureReal_nonneg
    (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
  have hL := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hl
  rw [ENNReal.toReal_ofReal hp] at hL
  exact hL.congr' ((eventually_mem_nhdsWithin).mono fun _ hr ↦
    (surfaceGaussianMass_layer μ x t hr).symm)

end LeanGeometry.Ilmanen1995
