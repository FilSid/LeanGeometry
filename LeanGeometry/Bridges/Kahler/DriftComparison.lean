module

public import LeanGeometry.Bridges.Kahler.WeightedStokes
import LeanGeometry.Bridges.Kahler.WeightedCompact
import LeanGeometry.Geometry.Kahler.DriftContinuity
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Analysis.IntegralBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted energy comparison above a threshold

A bounded smooth transition in the ratio lets the quadratic part of the
drift inequality absorb the derivative of a compactly supported cutoff.
The remaining error uses only the weighted mass of the original energy.
-/

public section
namespace LeanGeometry.Kahler

open KAWA MeasureTheory Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private noncomputable def comparisonTransition (v : FunR) (M : ℝ) : FunR :=
  ⟨(fun s ↦ Real.smoothTransition (s - M)) ∘ v,
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp_contMDiff
      v.contMDiff⟩

private theorem gradientPair_comparisonTransition (hw : IsPositiveForm w) (v p : FunR)
    (M : ℝ) (x : X) :
    hw.gradientPair (comparisonTransition v M) p x =
      deriv Real.smoothTransition (v x - M) * hw.gradientPair v p x := by
  have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  exact hw.gradientPair_comp_left v p (comparisonTransition v M) (EventuallyEq.refl _ _)
    ((hd _).hasDerivAt.scomp (v x) ((hasDerivAt_id' _).sub_const M) |>.congr_deriv (one_smul ℝ _))

private noncomputable def comparisonDrift (hw : IsPositiveForm w) (f P v : FunR) (x : X) : ℝ :=
  P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x

private theorem continuous_comparisonDrift (hw : IsPositiveForm w) (f P v : FunR) :
    Continuous (comparisonDrift hw f P v) :=
  ((P.contMDiff.continuous.pow 2).mul (hw.driftLaplacian_continuous f v)).add
    ((continuous_const.mul P.contMDiff.continuous).mul (hw.gradientPair_continuous P v))

private theorem comparisonTransition_mul_drift_nonneg (hw : IsPositiveForm w)
    (f P v : FunR) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤ 2 * v x * comparisonDrift hw f P v x)
    (x : X) : 0 ≤ comparisonTransition v M x * comparisonDrift hw f P v x := by
  by_cases hx : M < v x
  · have hd : 0 ≤ comparisonDrift hw f P v x :=
      nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) (hw.gradientSq_nonneg v x)).trans
        (hD x hx)) (mul_pos zero_lt_two (hM.trans_lt hx))
    exact mul_nonneg (Real.smoothTransition.nonneg _) hd
  · change 0 ≤ Real.smoothTransition (v x - M) * comparisonDrift hw f P v x
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx)), zero_mul]

private theorem cutoff_cross_term_le {P v D a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v)
    (hD : P ^ 2 * b ≤ 2 * v * D) (hc : c ^ 2 ≤ a * b) (χ : ℝ) :
    -(2 * χ * P ^ 2 * c) ≤ χ ^ 2 * D / 2 + 4 * (P ^ 2 * v) * a := by
  have hDn : 0 ≤ D :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg _) hb).trans hD) (mul_pos zero_lt_two hv)
  have h₁ := mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg (2 * χ)) (sq_nonneg (P ^ 2)))
  have h₂ := mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg (sq_nonneg (2 * χ)) (sq_nonneg P)) ha)
  have h₃ := sq_nonneg (χ ^ 2 * D / 2 - 4 * (P ^ 2 * v) * a)
  have hs : (2 * χ * P ^ 2 * c) ^ 2 ≤ (χ ^ 2 * D / 2 + 4 * (P ^ 2 * v) * a) ^ 2 := by
    calc
      _ ≤ (2 * χ) ^ 2 * (P ^ 2) ^ 2 * (a * b) := by nlinarith only [h₁]
      _ ≤ 8 * χ ^ 2 * D * (P ^ 2 * v) * a := by nlinarith only [h₂]
      _ ≤ _ := by nlinarith only [h₃]
  have hn : 0 ≤ χ ^ 2 * D / 2 + 4 * (P ^ 2 * v) * a := by positivity
  exact neg_le.mp (abs_le_of_sq_le_sq' hs hn).1

variable [T2Space X] [SigmaCompactSpace X]

private theorem cutoff_comparison_integral_le (hw : IsPositiveForm w)
    (f P v χ : FunR) {M ε : ℝ} (hM : 0 ≤ M) (hv : ∀ x, 0 ≤ v x)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤ 2 * v x * comparisonDrift hw f P v x)
    (hi : Integrable (fun x ↦ P x ^ 2 * v x) (hw.weightedVolume f))
    (hχ : HasCompactSupport χ) (hε : ∀ x, hw.gradientSq χ x ≤ ε) :
    let J := fun x ↦ χ x ^ 2 * (comparisonTransition v M x * comparisonDrift hw f P v x)
    Integrable J (hw.weightedVolume f) ∧
    (∫ x, J x ∂(hw.weightedVolume f)) ≤
      8 * ε * (∫ x, P x ^ 2 * v x ∂(hw.weightedVolume f)) := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let _ : IsFiniteMeasureOnCompacts μ := hw.weightedVolume_isFiniteMeasureOnCompacts f
  let ψ := comparisonTransition v M
  let D := comparisonDrift hw f P v
  let J := fun x ↦ χ x ^ 2 * (ψ x * D x)
  let t : FunR := (χ * χ) * ((P * P) * ψ)
  have hcχ : HasCompactSupport (fun x ↦ χ x * χ x) :=
    hχ.mul_right (f' := ⇑χ)
  have hct : HasCompactSupport t := hcχ.mul_right (f' := ⇑((P * P) * ψ))
  have jInt : Integrable J μ := by
    apply ((χ.contMDiff.continuous.pow 2).mul (ψ.contMDiff.continuous.mul
      (continuous_comparisonDrift hw f P v))).integrable_of_hasCompactSupport
    simp only [pow_two]
    exact hcχ.mul_right (f' := fun x ↦ ψ x * D x)
  have hder (x : X) : hw.gradientPair ψ v x =
      deriv Real.smoothTransition (v x - M) * hw.gradientSq v x := by
    rw [gradientPair_comparisonTransition, hw.gradientPair_self]
  have ht (x : X) : t x * hw.driftLaplacian f v x + hw.gradientPair t v x =
      J x + χ x ^ 2 * P x ^ 2 * deriv Real.smoothTransition (v x - M) * hw.gradientSq v x +
        ψ x * (2 * χ x * P x ^ 2 * hw.gradientPair χ v x) := by
    simp only [t, hw.gradientPair_mul_left, ContMDiffMap.coe_mul, Pi.mul_apply, hder, J, D,
      comparisonDrift]
    ring
  have hpoint (x : X) : J x / 2 - 4 * ε * (P x ^ 2 * v x) ≤
      t x * hw.driftLaplacian f v x + hw.gradientPair t v x := by
    rw [ht]
    have hpos : 0 ≤ χ x ^ 2 * P x ^ 2 * deriv Real.smoothTransition (v x - M) *
        hw.gradientSq v x := by
      have hψd := Real.smoothTransition.monotone.deriv_nonneg (x := v x - M)
      have hgrad := hw.gradientSq_nonneg v x
      positivity
    have hU : 0 ≤ P x ^ 2 * v x := mul_nonneg (sq_nonneg _) (hv x)
    have hε0 : 0 ≤ ε := (hw.gradientSq_nonneg χ x).trans (hε x)
    have hψ0 : 0 ≤ ψ x := Real.smoothTransition.nonneg _
    have hψ1 : ψ x ≤ 1 := Real.smoothTransition.le_one _
    by_cases hx : M < v x
    · have hb := cutoff_cross_term_le (hw.gradientSq_nonneg χ x) (hw.gradientSq_nonneg v x)
        (hM.trans_lt hx) (hD x hx) (hw.gradientPair_sq_le χ v x) (χ x)
      have hb' := mul_le_mul_of_nonneg_left hb hψ0
      have hχ' : ψ x * hw.gradientSq χ x ≤ ε :=
        (mul_le_of_le_one_left (hw.gradientSq_nonneg χ x) hψ1).trans (hε x)
      have hc := mul_le_mul_of_nonneg_left hχ' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hU)
      dsimp only [J]
      nlinarith only [hb', hc, hpos]
    · have hz : ψ x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hx))
      rw [show J x = 0 by simp [J, hz], hz, zero_mul, zero_div, zero_add, add_zero]
      exact (sub_nonpos_of_le (mul_nonneg (mul_nonneg (by norm_num) hε0) hU)).trans hpos
  have hiJ : Integrable (fun x ↦ J x / 2) μ := jInt.div_const _
  have hiU : Integrable (fun x ↦ 4 * ε * (P x ^ 2 * v x)) μ := hi.const_mul _
  have hbound := integral_mono (hiJ.sub hiU) (hw.integrable_drift_test f v t hct) hpoint
  rw [hw.integral_driftLaplacian f v t hct, integral_sub' hiJ hiU, integral_div, integral_const_mul]
    at hbound
  exact ⟨jInt, by linarith only [hbound]⟩

/-- For a nonnegative ratio v satisfying a quadratic drift inequality above M,
finite weighted mass of P²v forces both the drift and the gradient of v to
vanish there. Only compactly supported cutoffs with vanishing gradient bounds
and eventual value one at each point are needed. -/
theorem IsPositiveForm.drift_and_gradientSq_eq_zero_of_weighted_comparison
    (hw : IsPositiveForm w) (f P v : FunR) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ x, 0 < P x) (hv : ∀ x, 0 ≤ v x)
    (hD : ∀ x, M < v x → P x ^ 2 * hw.gradientSq v x ≤
      2 * v x * (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x))
    (hi : Integrable (fun x ↦ P x ^ 2 * v x) (hw.weightedVolume f))
    (χ : ℕ → FunR) (hχ : ∀ j, HasCompactSupport (χ j))
    (hχ₁ : ∀ x, ∀ᶠ j in atTop, χ j x = 1)
    (hχG : ∀ j x, hw.gradientSq (χ j) x ≤ 1 / ((j : ℝ) + 1)) :
    ∀ x, M < v x →
      (P x ^ 2 * hw.driftLaplacian f v x + 2 * P x * hw.gradientPair P v x = 0) ∧
      hw.gradientSq v x = 0 := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let μ := hw.weightedVolume f
  let _ : μ.IsOpenPosMeasure := hw.weightedVolume_isOpenPosMeasure f
  let ψ := comparisonTransition v M
  let D := comparisonDrift hw f P v
  let U := fun x ↦ P x ^ 2 * v x
  let J := fun x ↦ ψ x * D x
  let ε := fun j : ℕ ↦ 1 / ((j : ℝ) + 1)
  let K := fun j x ↦ χ j x ^ 2 * J x - 8 * ε j * U x
  have hJ (x : X) : 0 ≤ J x := comparisonTransition_mul_drift_nonneg hw f P v hM hD x
  have hU (x : X) : 0 ≤ U x := mul_nonneg (sq_nonneg _) (hv x)
  have hK (j : ℕ) : Integrable (K j) μ ∧ (∫ x, K j x ∂μ) ≤ 0 := by
    obtain ⟨hInt, hLe⟩ := cutoff_comparison_integral_le hw f P v (χ j)
      hM hv hD hi (hχ j) (hχG j)
    have hMul : Integrable (fun x ↦ 8 * ε j * U x) μ := hi.const_mul _
    refine ⟨hInt.sub hMul, ?_⟩
    dsimp only [K]
    rw [integral_sub hInt hMul, integral_const_mul]
    exact sub_nonpos.mpr hLe
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hLower (j : ℕ) : (fun x ↦ -8 * U x) ≤ᵐ[μ] K j := by
    refine ae_of_all μ fun x ↦ ?_
    have hε₁ : ε j ≤ 1 := by
      apply div_le_one_of_le₀
      · exact le_add_of_nonneg_left (Nat.cast_nonneg j)
      · positivity
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε₁
      (by norm_num : (0 : ℝ) ≤ 8)) (hU x)
    have hp := mul_nonneg (sq_nonneg (χ j x)) (hJ x)
    change -8 * U x ≤ χ j x ^ 2 * J x - 8 * ε j * U x
    linarith only [hb, hp]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ K j x) atTop (𝓝 (J x)) := by
    refine ae_of_all μ fun x ↦ ?_
    have hz : Tendsto (fun j ↦ J x - 8 * ε j * U x) atTop (𝓝 (J x)) := by
      simpa only [mul_zero, zero_mul, sub_zero] using
        tendsto_const_nhds.sub ((hε.const_mul 8).mul_const (U x) :
          Tendsto (fun j ↦ 8 * ε j * U x) atTop (𝓝 (8 * 0 * U x)))
    apply hz.congr'
    filter_upwards [hχ₁ x] with j hj
    simp only [K, hj, one_pow, one_mul]
  obtain ⟨hInt, hLe⟩ := integrable_of_tendsto_of_integral_le
    (fun j ↦ (hK j).1) (hi.const_mul (-8)) hLower (fun j ↦ (hK j).2) hlim
  have hz : (∫ x, J x ∂μ) = 0 := le_antisymm hLe (integral_nonneg hJ)
  have hae := (integral_eq_zero_iff_of_nonneg hJ hInt).mp hz
  have hzero : J = 0 := Measure.eq_of_ae_eq hae
    (ψ.contMDiff.continuous.mul (continuous_comparisonDrift hw f P v)) continuous_const
  intro x hx
  have hψ : 0 < ψ x := Real.smoothTransition.pos_of_pos (sub_pos.mpr hx)
  have hDx : D x = 0 := (mul_eq_zero.mp (congrFun hzero x)).resolve_left hψ.ne'
  have hxG := hD x hx
  change P x ^ 2 * hw.gradientSq v x ≤ 2 * v x * D x at hxG
  rw [hDx, mul_zero] at hxG
  exact ⟨hDx, le_antisymm (nonpos_of_mul_nonpos_right hxG (pow_pos (hP x) _))
    (hw.gradientSq_nonneg v x)⟩

omit [T2Space X] [SigmaCompactSpace X] in
/-- If the gradient of v vanishes above a threshold on a preconnected manifold,
a single point below the threshold gives the global bound. -/
theorem IsPositiveForm.le_of_gradientSq_eq_zero_above [PreconnectedSpace X]
    (hw : IsPositiveForm w) (v : FunR) {M : ℝ}
    (hG : ∀ x, M < v x → hw.gradientSq v x = 0)
    {x₀ : X} (h₀ : v x₀ ≤ M) (x : X) : v x ≤ M := by
  let ψ := comparisonTransition v M
  have hψ (z : X) : hw.gradientSq ψ z = 0 := by
    rw [← hw.gradientPair_self, gradientPair_comparisonTransition]
    by_cases hz : M < v z
    · rw [hw.gradientPair_comm v ψ, gradientPair_comparisonTransition, hw.gradientPair_self,
        hG z hz, mul_zero, mul_zero]
    · have hmin : IsLocalMin Real.smoothTransition (v z - M) := by
        apply (isMinOn_univ_iff.mpr ?_).isLocalMin univ_mem
        intro y
        rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hz))]
        exact Real.smoothTransition.nonneg y
      rw [hmin.deriv_eq_zero, zero_mul]
  have hloc : IsLocallyConstant (ψ : X → ℝ) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    let e := achart V z
    have hz : z ∈ e.val.source := mem_chart_source _ _
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hz)
    filter_upwards [e.val.open_source.eventually_mem hz,
      (e.val.continuousAt hz).eventually (Metric.ball_mem_nhds (e.val z) hr)] with y hy hy'
    have hd (a : V) (ha : a ∈ Metric.ball (e.val z) r) :
        DifferentiableWithinAt ℝ (ψ ∘ e.val.symm) (Metric.ball (e.val z) r) a :=
      ((smooth_in_chart ψ e (hb ha)).differentiableAt (by simp)).differentiableWithinAt
    have hg (a : V) (ha : a ∈ Metric.ball (e.val z) r) :
        fderiv ℝ (ψ ∘ e.val.symm) a = 0 :=
      (hw.gradientSq_eq_zero_iff ψ e (hb ha)).mp (hψ (e.val.symm a))
    have he := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected hd hg
      hy' (Metric.mem_ball_self hr)
    simpa only [Function.comp_apply, e.val.left_inv hy, e.val.left_inv hz] using he
  have he := hloc.apply_eq_of_preconnectedSpace x x₀
  change Real.smoothTransition (v x - M) = Real.smoothTransition (v x₀ - M) at he
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₀),
    Real.smoothTransition.zero_iff_nonpos] at he
  exact sub_nonpos.mp he

end LeanGeometry.Kahler
