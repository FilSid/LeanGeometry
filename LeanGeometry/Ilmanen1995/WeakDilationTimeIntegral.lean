module

public import LeanGeometry.Ilmanen1995.WeakDilationBrakke
public import LeanGeometry.Ilmanen1995.ProperMaterialTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Interval mass identity for the dilated weak shrinker -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The signed spatial mass derivative of the explicit weak shrinker
trajectory is continuous on every closed interval of negative times.
The rate is evaluated on the position–plane varifold. -/
public theorem continuousOn_weakShrinkerDilatedVarifold_mass_rate
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {u v : ℝ} (hv : v < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ContinuousOn (fun s ↦ ∫ q, fderiv ℝ φ q.1 (weakShrinkerLiftedMeanCurvature s q) -
      φ q.1 * ‖weakShrinkerLiftedMeanCurvature s q‖ ^ 2 ∂weakShrinkerDilatedVarifold W s) (Icc u v) := by
  let μ := surfaceVarifoldMass W
  let : IsFiniteMeasureOnCompacts μ := isFiniteMeasureOnCompacts_surfaceVarifoldMass W
  let a (s : ℝ) := Real.sqrt (-s)
  let d (z : ℝ × E) := -φ (a z.1 • z.2) - (a z.1 / 2) * fderiv ℝ φ (a z.1 • z.2) z.2
  have ha : Continuous a := Real.continuous_sqrt.comp continuous_neg
  have hMul : Continuous (fun z : ℝ × E ↦ a z.1 • z.2) := (ha.comp continuous_fst).smul continuous_snd
  have hd : Continuous d :=
    (hφ.continuous.comp hMul).neg.sub (((ha.comp continuous_fst).div_const 2).mul
      (((hφ.continuous_fderiv one_ne_zero).comp hMul).clm_apply continuous_snd))
  obtain ⟨R, _, hSupp⟩ := hφc.isBounded.subset_ball_lt 0 (0 : E)
  let K := Metric.closedBall (0 : E) (R / a v)
  have hv' : 0 < a v := Real.sqrt_pos.mpr (neg_pos.mpr hv)
  have hZero (s : ℝ) (hs : s ∈ Icc u v) (x : E) (hx : x ∉ K) : d (s, x) = 0 := by
    have hNot : a s • x ∉ tsupport φ := by
      intro h
      have hxK : R / a v < ‖x‖ := by
        apply lt_of_not_ge
        intro hxR
        exact hx (by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hxR)
      have hR : ‖a s • x‖ < R := by
        simpa only [Metric.mem_ball, dist_zero_right] using hSupp h
      have hScale : a v ≤ a s := Real.sqrt_le_sqrt (neg_le_neg hs.2)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hR
      have hxR := (div_lt_iff₀ hv').mp hxK
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hScale (norm_nonneg x)))
        (by linarith only [hR, hxR])
    have hEv : φ =ᶠ[𝓝 (a s • x)] fun _ ↦ (0 : ℝ) :=
      (isClosed_tsupport φ).isOpen_compl.eventually_mem hNot |>.mono fun _ hz ↦
        notMem_support.mp (fun hn ↦ hz (subset_tsupport φ hn))
    have hF : fderiv ℝ φ (a s • x) = 0 := by rw [hEv.fderiv_eq]; simp
    simp only [d, hEv.self_of_nhds, hF, zero_apply, neg_zero, mul_zero, sub_zero]
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcont := (integrable_continuousOn_integral_of_fixed_compact_support μ hK d
    hd.continuousOn hZero).2
  refine hcont.congr fun s hs ↦ ?_
  have hs₀ := hs.2.trans_lt hv
  have h₁ := hasDerivAt_weakShrinkerDilatedVarifold_mass W hW hs₀ hφ hφc
  have h₂ := hasDerivAt_integral_dilateAreaMeasure_sqrt_neg μ hφ hφc hs₀
  simp only [surfaceVarifoldMass_weakShrinkerDilatedVarifold] at h₁
  exact h₁.unique h₂

/-- The interval equality for signed product tests `χ(s) φ(x)` on negative
times. It retains both the time derivative of the test and the lifted
normal drift–dissipation rate. -/
public theorem intervalIntegral_weakShrinkerDilatedVarifold_weighted_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    let A (s : ℝ) := ∫ x, φ x ∂surfaceVarifoldMass (weakShrinkerDilatedVarifold W s)
    let R (s : ℝ) := ∫ q, fderiv ℝ φ q.1 (weakShrinkerLiftedMeanCurvature s q) -
      φ q.1 * ‖weakShrinkerLiftedMeanCurvature s q‖ ^ 2 ∂weakShrinkerDilatedVarifold W s
    IntervalIntegrable (fun s ↦ deriv χ s * A s + χ s * R s) volume u v ∧
      (∫ s in u..v, deriv χ s * A s + χ s * R s) = χ v * A v - χ u * A u := by
  intro A R
  have hA (s : ℝ) (hs : s ∈ Icc u v) : HasDerivAt A (R s) s :=
    hasDerivAt_weakShrinkerDilatedVarifold_mass W hW (hs.2.trans_lt hv) hφ hφc
  have hAc : ContinuousOn A (Icc u v) := fun s hs ↦ (hA s hs).continuousAt.continuousWithinAt
  have hRc : ContinuousOn R (Icc u v) :=
    continuousOn_weakShrinkerDilatedVarifold_mass_rate W hW hv hφ hφc
  have hdχ : Continuous (deriv χ) := hχ.continuous_deriv_one
  have hRate : ContinuousOn (fun s ↦ deriv χ s * A s + χ s * R s) (Icc u v) :=
    (hdχ.continuousOn.mul hAc).add (hχ.continuous.continuousOn.mul hRc)
  have hInt := hRate.intervalIntegrable_of_Icc (μ := volume) huv
  refine ⟨hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (hχ.continuous.continuousOn.mul hAc) ?_ hInt⟩
  intro s hs
  exact (hχ.differentiable_one s).hasDerivAt.mul (hA s (Ioo_subset_Icc_self hs))

/-- The time-independent spatial test version of the signed interval
identity. -/
public theorem intervalIntegral_weakShrinkerDilatedVarifold_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    let A (s : ℝ) := ∫ x, φ x ∂surfaceVarifoldMass (weakShrinkerDilatedVarifold W s)
    let R (s : ℝ) := ∫ q, fderiv ℝ φ q.1 (weakShrinkerLiftedMeanCurvature s q) -
      φ q.1 * ‖weakShrinkerLiftedMeanCurvature s q‖ ^ 2 ∂weakShrinkerDilatedVarifold W s
    IntervalIntegrable R volume u v ∧ (∫ s in u..v, R s) = A v - A u := by
  simpa only [deriv_const, zero_mul, one_mul, zero_add] using
    intervalIntegral_weakShrinkerDilatedVarifold_weighted_mass W hW huv hv hφ hφc
      (χ := fun _ ↦ (1 : ℝ)) contDiff_const

/-- Linearly combine the interval identity for a finite collection of
signed product tests. Each test may have its own spatial support and time
coefficient. -/
public theorem intervalIntegral_weakShrinkerDilatedVarifold_sum_weighted_mass
    (W : Measure (SurfaceVarifoldPoint E)) [IsFiniteMeasureOnCompacts W]
    (hW : IsWeakStaticSurfaceShrinker W) {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    {ι : Type*} (indices : Finset ι) (φ : ι → E → ℝ) (χ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ indices, ContDiff ℝ 1 (φ i)) (hφc : ∀ i ∈ indices, HasCompactSupport (φ i))
    (hχ : ∀ i ∈ indices, ContDiff ℝ 1 (χ i)) :
    let A (i : ι) (s : ℝ) := ∫ x, φ i x ∂surfaceVarifoldMass (weakShrinkerDilatedVarifold W s)
    let R (i : ι) (s : ℝ) := ∫ q, fderiv ℝ (φ i) q.1 (weakShrinkerLiftedMeanCurvature s q) -
      φ i q.1 * ‖weakShrinkerLiftedMeanCurvature s q‖ ^ 2 ∂weakShrinkerDilatedVarifold W s
    (∫ s in u..v, ∑ i ∈ indices, (deriv (χ i) s * A i s + χ i s * R i s)) =
      (∑ i ∈ indices, χ i v * A i v) - ∑ i ∈ indices, χ i u * A i u := by
  intro A R
  have hLocal (i : ι) (hi : i ∈ indices) :
      IntervalIntegrable (fun s ↦ deriv (χ i) s * A i s + χ i s * R i s) volume u v ∧
      (∫ s in u..v, deriv (χ i) s * A i s + χ i s * R i s) = χ i v * A i v - χ i u * A i u :=
    intervalIntegral_weakShrinkerDilatedVarifold_weighted_mass W hW huv hv
      (hφ i hi) (hφc i hi) (hχ i hi)
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (hLocal i hi).1), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i hi ↦ (hLocal i hi).2)

end LeanGeometry.Ilmanen1995
