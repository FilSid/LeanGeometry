module

public import LeanGeometry.Ilmanen1995.WeakAreaBlowup
public import LeanGeometry.Ilmanen1995.GaussianAreaRatio
import LeanGeometry.Ilmanen1995.VagueCurvatureBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity of Gaussian mass under vague convergence with a uniform area ratio -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian integration in dimension two with the backward time convention. -/
@[expose] public noncomputable def surfaceGaussianMass (μ : Measure E) (y : E) (s t : ℝ) :=
  ∫ x, backwardGaussian 2 s (x - y) t ∂μ

omit [BorelSpace E] [MeasurableSpace E] in
private theorem continuous_gaussian (y : E) (s t : ℝ) :
    Continuous (fun x ↦ backwardGaussian 2 s (x-y) t) := by
  unfold backwardGaussian
  fun_prop

/-- The centered area ratio guarantees integrability, including on
noncompact surfaces. -/
public theorem integrable_surfaceGaussian_of_area_ratio (μ : Measure E) (y : E)
    {s t D : ℝ} (ht : t < s) (hD : 0 ≤ D)
    (hArea : ∀ r > 0, μ (Metric.ball y r) ≤ ENNReal.ofReal (D*Real.pi*r^2)) :
    Integrable (fun x ↦ backwardGaussian 2 s (x-y) t) μ ∧ surfaceGaussianMass μ y s t ≤ D := by
  have h := lintegral_backwardGaussian_two_le_of_area_ratio μ y ht hD hArea
  have hm := (continuous_gaussian y s t).aestronglyMeasurable (μ := μ)
  have hn : ∀ᵐ x ∂μ, 0 ≤ backwardGaussian 2 s (x-y) t := .of_forall fun _ ↦
    (backwardGaussian_pos _ ht _).le
  constructor
  · exact ⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  · rw [surfaceGaussianMass,integral_eq_lintegral_of_nonneg_ae hn hm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hD)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gaussian_tail_comparison (y : E) {s t : ℝ} (ht : t < s) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ x : E, R ≤ ‖x-y‖ →
      backwardGaussian 2 s (x-y) t ≤ ε * backwardGaussian 2 (2*s-t) (x-y) t := by
  let a := s-t
  have ha : 0 < a := sub_pos.mpr ht
  refine ⟨Real.sqrt (8*a*(2/ε)),fun x hx ↦ ?_⟩
  let u := ‖x-y‖^2 / (8*a)
  have hu : 2/ε ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity : 0 < 8*a),mul_comm]
    exact (Real.sqrt_le_iff.mp hx).2
  have he' : 2 * Real.exp (-u) ≤ ε := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ he).mp (hu.trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp u)))
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  simp only [backwardGaussian,hdim,Real.rpow_neg_one]
  rw [show 2*s-t-t = 2*a by dsimp [a]; ring,
    show -‖x-y‖^2 / (4*(s-t)) = -u + -u by change -‖x-y‖^2 / (4*a) = _; dsimp [u]; field_simp; ring,
    show -‖x-y‖^2 / (4*(2*a)) = -u by dsimp [u]; ring,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
  change (4*Real.pi*a)⁻¹ * _ ≤ _
  exact le_of_eq (by field_simp)

variable [ProperSpace E]

/-- The quadratic estimate prevents escape of Gaussian mass at infinity
under vague limits. Only eventual area growth is needed and it is
required only at the Gaussian center. -/
public theorem VagueMeasureTendsto.tendsto_surfaceGaussianMass
    {ι : Type*} {l : Filter ι} [l.NeBot] {μ : ι → Measure E} {ν : Measure E} [ν.Regular]
    (h : VagueMeasureTendsto μ l ν) (y : E) {s t D : ℝ} (ht : t < s) (hD : 0 ≤ D)
    (hb : ∀ᶠ j in l, ∀ r > 0, μ j (Metric.ball y r) ≤ ENNReal.ofReal (D*Real.pi*r^2)) :
    Tendsto (fun j ↦ surfaceGaussianMass (μ j) y s t) l (𝓝 (surfaceGaussianMass ν y s t)) := by
  have hν (r : ℝ) (hr : 0 < r) :=
    h.measure_open_le_of_tendsto_bound Metric.isOpen_ball tendsto_const_nhds
      (hb.mono fun _ hj ↦ hj r hr)
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (4 * (D+1))
  have hd : 0 < δ := by dsimp only [δ]; positivity
  have hδ : δ * D < ε/4 := by
    rw [show δ * D = ε/4 * (D/(D+1)) by dsimp only [δ]; field_simp]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr
      (lt_add_one D))
  let f := fun x ↦ backwardGaussian 2 s (x-y) t
  let g := fun x ↦ backwardGaussian 2 (2*s-t) (x-y) t
  let ψ := fun x ↦ max (f x - δ * g x) 0
  have htg : t < 2*s-t := by linarith
  have hf : Continuous f := continuous_gaussian _ _ _
  have hg : Continuous g := continuous_gaussian _ _ _
  have hψ : Continuous ψ := (hf.sub (continuous_const.mul hg)).max continuous_const
  obtain ⟨R,hR⟩ := gaussian_tail_comparison y ht hd
  have hK : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall y R)
    intro x hx
    have hr : R ≤ ‖x-y‖ := (lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_eq_norm]
      using hx : ¬ ‖x-y‖ ≤ R)).le
    exact max_eq_right (sub_nonpos.mpr (hR x hr))
  have hB (m : Measure E) (hm : ∀ r > 0,
      m (Metric.ball y r) ≤ ENNReal.ofReal (D*Real.pi*r^2)) :
      |surfaceGaussianMass m y s t - ∫ x, ψ x ∂m| < ε/4 := by
    obtain ⟨hFi,_⟩ := integrable_surfaceGaussian_of_area_ratio m y ht hD hm
    obtain ⟨hGi,hGe⟩ := integrable_surfaceGaussian_of_area_ratio m y htg hD hm
    have hle (x : E) : ψ x ≤ f x := max_le
      (sub_le_self _ (mul_nonneg hd.le (backwardGaussian_pos _ htg _).le))
      (backwardGaussian_pos _ ht _).le
    have hi : Integrable ψ m := hFi.mono_nonneg hψ.aestronglyMeasurable
      (.of_forall fun _ ↦ le_max_right _ _) (.of_forall hle)
    rw [surfaceGaussianMass,abs_of_nonneg (sub_nonneg.mpr (integral_mono hi hFi hle)),
      ← integral_sub hFi hi]
    refine lt_of_le_of_lt (integral_mono (hFi.sub hi) (hGi.const_mul δ) ?_) ?_
    · exact fun x ↦ sub_le_comm.mp (le_max_left (f x - δ * g x) _)
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hGe hd.le).trans_lt hδ
  filter_upwards [hb,(h ψ hψ hK).eventually (Metric.ball_mem_nhds _ (half_pos he))] with j hj hj'
  rw [Real.dist_eq,abs_lt] at hj' ⊢
  obtain ⟨hu,hu'⟩ := abs_lt.mp (hB (μ j) hj)
  obtain ⟨hv,hv'⟩ := abs_lt.mp (hB ν hν)
  constructor <;> linarith

end LeanGeometry.Ilmanen1995
