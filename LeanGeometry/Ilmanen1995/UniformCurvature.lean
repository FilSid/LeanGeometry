module

public import LeanGeometry.Ilmanen1995.IntegralCurvature
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform constants in Ilmanen's integral curvature estimate

The heat-kernel lower bound gives a quadratic mass bound, and the same mass
bound controls both the local area ratio and the Gaussian localization error.
The geometric small-parameter slice estimate and monotonicity inputs appear
explicitly in the final averaging lemma.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set intervalIntegral
open scoped ENNReal

/-- The quadratic mass constant obtained with the pole one squared radius ahead. -/
noncomputable def gaussianBallGrowthConstant : ℝ := 4 * Real.pi * Real.exp (1 / 4)

/-- The coefficient of the initial area-ratio bound in the cylinder estimate. -/
noncomputable def integralCurvatureConstant : ℝ :=
  16 * Real.pi * Real.exp 1 + 104 * gaussianBallGrowthConstant

theorem integralCurvatureConstant_pos : 0 < integralCurvatureConstant := by
  unfold integralCurvatureConstant gaussianBallGrowthConstant
  positivity

/-- Lower bound for the backward heat kernel of a surface on a ball of radius
`r` at time `s` with pole time `s+r^2`. -/
theorem backwardGaussian_two_lower_on_ball {E : Type*} [NormedAddCommGroup E]
    {r s : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ ≤ r) :
    (gaussianBallGrowthConstant * r ^ 2)⁻¹ ≤
      Huisken1990.backwardGaussian 2 (s + r ^ 2) x s := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hExponent : -(1 / 4 : ℝ) ≤ -‖x‖ ^ 2 / (4 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2]
  have hdim : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  rw [Huisken1990.backwardGaussian, hdim, Real.rpow_neg_one, add_sub_cancel_left]
  calc
    _ = (4 * Real.pi * r ^ 2)⁻¹ * Real.exp (-(1 / 4 : ℝ)) := by
      rw [gaussianBallGrowthConstant, Real.exp_neg]
      field_simp [Real.pi_ne_zero, Real.exp_ne_zero, hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)

/-- Gaussian mass control implies quadratic material area growth with an
explicit constant. The measure already includes the immersion multiplicity. -/
theorem measure_norm_lt_le_of_backwardGaussian_two
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure P) (X : P → E) (hX : Measurable X)
    {r s D : ℝ} (hr : 0 < r)
    (hGaussian : (∫⁻ p, ENNReal.ofReal
      (Huisken1990.backwardGaussian 2 (s + r ^ 2) (X p) s) ∂μ) ≤ ENNReal.ofReal D) :
    μ {p | ‖X p‖ < r} ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * r ^ 2) := by
  let B := {p | ‖X p‖ < r}
  let c := gaussianBallGrowthConstant * r ^ 2
  have hc : 0 < c := by unfold c gaussianBallGrowthConstant; positivity
  have hB : MeasurableSet B := measurableSet_lt hX.norm measurable_const
  have hMass : ENNReal.ofReal c⁻¹ * μ B ≤ ENNReal.ofReal D := calc
    _ = ∫⁻ p, B.indicator (fun _ ↦ ENNReal.ofReal c⁻¹) p ∂μ :=
      (lintegral_indicator_const hB _).symm
    _ ≤ ∫⁻ p, ENNReal.ofReal
        (Huisken1990.backwardGaussian 2 (s + r ^ 2) (X p) s) ∂μ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ B
      · rw [indicator_of_mem hp]
        exact ENNReal.ofReal_le_ofReal (backwardGaussian_two_lower_on_ball hr
          (le_of_lt (show ‖X p‖ < r from hp)))
      · rw [indicator_of_notMem hp]
        exact zero_le
    _ ≤ _ := hGaussian
  have hCancel : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have hBound := mul_le_mul_right hMass (ENNReal.ofReal c)
  change ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * μ B) ≤ ENNReal.ofReal c * ENNReal.ofReal D
    at hBound
  rw [← mul_assoc, hCancel, one_mul, ← ENNReal.ofReal_mul hc.le] at hBound
  change μ B ≤ _
  simpa only [c, mul_right_comm gaussianBallGrowthConstant (r ^ 2) D] using hBound

theorem average_mean_sq_le_of_uniform_gaussian_mass
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r t D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (μ : ℝ → Measure P) (X N H : ℝ → P → E)
    (hX : ∀ s ∈ Icc (t - r ^ 2) t, Measurable (X s))
    (hN : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p, ‖N s p‖ ≤ ‖X s p‖)
    (hGaussian : ∀ s ∈ Icc (t - r ^ 2) t, ∀ q : ℝ, 0 < q →
      (∫⁻ p, ENNReal.ofReal
        (Huisken1990.backwardGaussian 2 (s + q ^ 2) (X s p) s) ∂(μ s)) ≤ ENNReal.ofReal D) :
    let B (s : ℝ) := {p | ‖X s p‖ < 2 * r}
    let H₂ (s : ℝ) := ∫ p in B s, ‖H s p‖ ^ 2 ∂(μ s)
    let W (s : ℝ) (p : P) := Huisken1990.backwardGaussian 2 (t + r ^ 2) (X s p) s *
      ‖H s p + (2 * (t + r ^ 2 - s))⁻¹ • N s p‖ ^ 2
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H s p‖ ^ 2) (B s) (μ s)) →
    (∀ᵐ s ∂(volume.restrict (Icc (t - r ^ 2) t)), Integrable (W s) (μ s)) →
    IntervalIntegrable H₂ volume (t - r ^ 2) t →
    IntervalIntegrable (fun s ↦ ∫ p, W s p ∂(μ s)) volume (t - r ^ 2) t →
    (∫ s in (t - r ^ 2)..t, (∫ p, W s p ∂(μ s))) ≤ D →
    (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, H₂ s) ≤
      (16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D := by
  intro B H₂ W hHi hWi hHt hWt hG
  let C₇ := gaussianBallGrowthConstant
  have h2r : 0 < 2 * r := by positivity
  have hMass₂ (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) :
      μ s (B s) ≤ ENNReal.ofReal ((4 * C₇ * D) * r ^ 2) := by
    have h := measure_norm_lt_le_of_backwardGaussian_two (μ s) (X s) (hX s hs) h2r
      (hGaussian s hs (2 * r) h2r)
    rwa [show C₇ * D * (2 * r) ^ 2 = (4 * C₇ * D) * r ^ 2 by ring] at h
  calc
    _ ≤ 16 * Real.pi * Real.exp 1 * D + 2 * (4 * C₇ * D) :=
      average_mean_sq_le_of_gaussian_dissipation_ae hr (by dsimp [C₇, gaussianBallGrowthConstant]; positivity)
        μ B X N H (fun s hs ↦ measurableSet_lt (hX s hs).norm measurable_const)
        (fun _ _ _ hp ↦ le_of_lt hp) (fun _ hs p _ ↦ hN _ hs p)
        hMass₂ hHi hWi hHt hWt hG
    _ = _ := by dsimp [C₇]; ring

/-- A uniform coefficient for the averaging step of (11).

The slice inequality is needed only for parameters in `(0,1]`, using the
actual area ratio on the ball of radius `2*r`. The two Gaussian hypotheses
are the mass and integrated defect estimates that must be supplied by
monotonicity for the flow. The displayed coefficient is fixed before the
flow, ambient space, radius, time, and parameter are chosen. -/
theorem average_curvature_le_with_uniform_constant
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r t D g : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (μ : ℝ → Measure P) (X N H : ℝ → P → E) (A : ℝ → ℝ)
    (hX : ∀ s ∈ Icc (t - r ^ 2) t, Measurable (X s))
    (hN : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p, ‖N s p‖ ≤ ‖X s p‖)
    (hGaussian : ∀ s ∈ Icc (t - r ^ 2) t, ∀ q : ℝ, 0 < q →
      (∫⁻ p, ENNReal.ofReal
        (Huisken1990.backwardGaussian 2 (s + q ^ 2) (X s p) s) ∂(μ s)) ≤ ENNReal.ofReal D)
    (hA : IntervalIntegrable A volume (t - r ^ 2) t)
    (hA₀ : ∀ s ∈ Icc (t - r ^ 2) t, 0 ≤ A s) :
    let B (s : ℝ) := {p | ‖X s p‖ < 2 * r}
    let H₂ (s : ℝ) := ∫ p in B s, ‖H s p‖ ^ 2 ∂(μ s)
    let W (s : ℝ) (p : P) := Huisken1990.backwardGaussian 2 (t + r ^ 2) (X s p) s *
      ‖H s p + (2 * (t + r ^ 2 - s))⁻¹ • N s p‖ ^ 2
    let D' (s : ℝ) := sSup ((fun q : ℝ ↦
      (μ s).real {p | ‖X s p‖ < q} / (Real.pi * q ^ 2)) '' Ioc 0 (2 * r))
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H s p‖ ^ 2) (B s) (μ s)) →
    (∀ s ∈ Icc (t - r ^ 2) t, Integrable (W s) (μ s)) →
    IntervalIntegrable H₂ volume (t - r ^ 2) t →
    IntervalIntegrable (fun s ↦ ∫ p, W s p ∂(μ s)) volume (t - r ^ 2) t →
    (∫ s in (t - r ^ 2)..t, (∫ p, W s p ∂(μ s))) ≤ D →
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s ∈ Icc (t - r ^ 2) t,
      (1 - ε) * A s ≤ H₂ s + (8 * Real.pi * g + 96 * Real.pi * D' s / ε)) →
    ∀ ε : ℝ, 0 < ε →
      (1 - ε) * (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) ≤
        8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  intro B H₂ W D' hHi hWi hHt hWt hG hSlice ε hε
  let C₇ := gaussianBallGrowthConstant
  let Q := C₇ * D / Real.pi
  let K := (16 * Real.pi * Real.exp 1 + 8 * C₇) * D
  have hC₇ : 0 ≤ C₇ := by unfold C₇ gaussianBallGrowthConstant; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h2r : 0 < 2 * r := by positivity
  have hArea (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) (q : ℝ) (hq : 0 < q) :
      μ s {p | ‖X s p‖ < q} ≤ ENNReal.ofReal (C₇ * D * q ^ 2) :=
    measure_norm_lt_le_of_backwardGaussian_two (μ s) (X s) (hX s hs) hq (hGaussian s hs q hq)
  have hRadiusSet : (Ioc (0 : ℝ) (2 * r)).Nonempty := ⟨2 * r, h2r, le_rfl⟩
  have hRatio (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) : D' s ≤ Q := by
    apply csSup_le (hRadiusSet.image _)
    rintro _ ⟨q, hq, rfl⟩
    have hMass := hArea s hs q hq.1
    have hMassReal : (μ s).real {p | ‖X s p‖ < q} ≤ C₇ * D * q ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ C₇ * D * q ^ 2)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    apply (div_le_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hq.1))).2
    calc
      _ ≤ C₇ * D * q ^ 2 := hMassReal
      _ = Q * (Real.pi * q ^ 2) := by dsimp [Q]; field_simp
  have hMean : (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, H₂ s) ≤ K :=
    average_mean_sq_le_of_uniform_gaussian_mass hr hD μ X N H hX hN hGaussian hHi
      ((ae_restrict_mem measurableSet_Icc).mono hWi) hHt hWt hG
  have hOut := average_curvature_le_of_small_parameter_slice hr hg hQ hK hA hHt hA₀
    (fun δ hδ hδ₁ s hs ↦ (hSlice δ hδ hδ₁ s hs).trans
      (add_le_add_right (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hRatio s hs)
          (by positivity : 0 ≤ 96 * Real.pi)) hδ.le) _) _)) hMean hε
  convert hOut using 1
  unfold integralCurvatureConstant
  dsimp [K, Q, C₇]
  field_simp [Real.pi_ne_zero]
  ring

/-- The temporal estimate after retaining the full coefficient on the inner
ball by absorbing only on the transition annulus. The annular slice estimate,
the two Gaussian comparisons, and the local integrability hypotheses are
supplied explicitly. -/
theorem average_curvature_le_of_annular_slice_ae
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r t D g : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (μ : ℝ → Measure P) (X N H : ℝ → P → E) (A : ℝ → ℝ)
    (hX : ∀ s ∈ Icc (t - r ^ 2) t, Measurable (X s))
    (hN : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p, ‖N s p‖ ≤ ‖X s p‖)
    (hGaussian : ∀ s ∈ Icc (t - r ^ 2) t, ∀ q : ℝ, 0 < q →
      (∫⁻ p, ENNReal.ofReal
        (Huisken1990.backwardGaussian 2 (s + q ^ 2) (X s p) s) ∂(μ s)) ≤ ENNReal.ofReal D)
    (hA : IntervalIntegrable A volume (t - r ^ 2) t) :
    let B (s : ℝ) := {p | ‖X s p‖ < 2 * r}
    let H₂ (s : ℝ) := ∫ p in B s, ‖H s p‖ ^ 2 ∂(μ s)
    let W (s : ℝ) (p : P) := Huisken1990.backwardGaussian 2 (t + r ^ 2) (X s p) s *
      ‖H s p + (2 * (t + r ^ 2 - s))⁻¹ • N s p‖ ^ 2
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H s p‖ ^ 2) (B s) (μ s)) →
    (∀ᵐ s ∂(volume.restrict (Icc (t - r ^ 2) t)), Integrable (W s) (μ s)) →
    IntervalIntegrable H₂ volume (t - r ^ 2) t →
    IntervalIntegrable (fun s ↦ ∫ p, W s p ∂(μ s)) volume (t - r ^ 2) t →
    (∫ s in (t - r ^ 2)..t, (∫ p, W s p ∂(μ s))) ≤ D →
    (∀ s ∈ Icc (t - r ^ 2) t,
      A s ≤ H₂ s + 8 * Real.pi * g + 24 * (r ^ 2)⁻¹ * (μ s).real (B s)) →
    (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) ≤
      8 * Real.pi * g + integralCurvatureConstant * D := by
  intro B H₂ W hHi hWi hHt hWt hG hSlice
  let c := 8 * Real.pi * g + 96 * gaussianBallGrowthConstant * D
  have hr2 : 0 < r ^ 2 := by positivity
  have h2r : 0 < 2 * r := by positivity
  have hMean := average_mean_sq_le_of_uniform_gaussian_mass hr hD μ X N H hX hN hGaussian
    hHi hWi hHt hWt hG
  have hLocal (s : ℝ) (hs : s ∈ Icc (t - r ^ 2) t) : A s ≤ H₂ s + c := by
    have hMass : μ s (B s) ≤ ENNReal.ofReal (gaussianBallGrowthConstant * D * (2 * r) ^ 2) :=
      measure_norm_lt_le_of_backwardGaussian_two (μ s) (X s) (hX s hs) h2r (hGaussian s hs (2 * r) h2r)
    have hMassReal : (μ s).real (B s) ≤ gaussianBallGrowthConstant * D * (2 * r) ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal
        (by unfold gaussianBallGrowthConstant; positivity : 0 ≤ gaussianBallGrowthConstant * D * (2 * r) ^ 2)]
        using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    calc
      _ ≤ H₂ s + 8 * Real.pi * g + 24 * (r ^ 2)⁻¹ * (μ s).real (B s) := hSlice s hs
      _ ≤ H₂ s + 8 * Real.pi * g + 24 * (r ^ 2)⁻¹ * (gaussianBallGrowthConstant * D * (2 * r) ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hMassReal (by positivity : 0 ≤ 24 * (r ^ 2)⁻¹)) _
      _ = _ := by dsimp only [c]; field_simp; ring
  have hIntegrated := intervalIntegral.integral_mono_on (sub_le_self t hr2.le) hA
    (hHt.add intervalIntegrable_const) hLocal
  rw [intervalIntegral.integral_add hHt intervalIntegrable_const, intervalIntegral.integral_const,
    sub_sub_cancel, smul_eq_mul] at hIntegrated
  have hAverage := mul_le_mul_of_nonneg_left hIntegrated (inv_nonneg.mpr hr2.le)
  rw [mul_add, ← mul_assoc (r ^ 2)⁻¹ (r ^ 2), inv_mul_cancel₀ hr2.ne', one_mul] at hAverage
  unfold integralCurvatureConstant
  dsimp only [c] at hAverage
  linarith only [hAverage, hMean]

/-- The temporal estimate after retaining the full coefficient on the inner
ball by absorbing only on the transition annulus. The annular slice estimate,
the two Gaussian comparisons, and the local integrability hypotheses are
supplied explicitly. -/
theorem average_curvature_le_of_annular_slice
    {P E : Type*} [MeasurableSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r t D g : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (μ : ℝ → Measure P) (X N H : ℝ → P → E) (A : ℝ → ℝ)
    (hX : ∀ s ∈ Icc (t - r ^ 2) t, Measurable (X s))
    (hN : ∀ s ∈ Icc (t - r ^ 2) t, ∀ p, ‖N s p‖ ≤ ‖X s p‖)
    (hGaussian : ∀ s ∈ Icc (t - r ^ 2) t, ∀ q : ℝ, 0 < q →
      (∫⁻ p, ENNReal.ofReal
        (Huisken1990.backwardGaussian 2 (s + q ^ 2) (X s p) s) ∂(μ s)) ≤ ENNReal.ofReal D)
    (hA : IntervalIntegrable A volume (t - r ^ 2) t) :
    let B (s : ℝ) := {p | ‖X s p‖ < 2 * r}
    let H₂ (s : ℝ) := ∫ p in B s, ‖H s p‖ ^ 2 ∂(μ s)
    let W (s : ℝ) (p : P) := Huisken1990.backwardGaussian 2 (t + r ^ 2) (X s p) s *
      ‖H s p + (2 * (t + r ^ 2 - s))⁻¹ • N s p‖ ^ 2
    (∀ s ∈ Icc (t - r ^ 2) t, IntegrableOn (fun p ↦ ‖H s p‖ ^ 2) (B s) (μ s)) →
    (∀ s ∈ Icc (t - r ^ 2) t, Integrable (W s) (μ s)) →
    IntervalIntegrable H₂ volume (t - r ^ 2) t →
    IntervalIntegrable (fun s ↦ ∫ p, W s p ∂(μ s)) volume (t - r ^ 2) t →
    (∫ s in (t - r ^ 2)..t, (∫ p, W s p ∂(μ s))) ≤ D →
    (∀ s ∈ Icc (t - r ^ 2) t,
      A s ≤ H₂ s + 8 * Real.pi * g + 24 * (r ^ 2)⁻¹ * (μ s).real (B s)) →
    (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) ≤
      8 * Real.pi * g + integralCurvatureConstant * D := by
  intro B H₂ W hHi hWi hHt hWt hG hSlice
  exact average_curvature_le_of_annular_slice_ae hr hD μ X N H A hX hN hGaussian hA
    hHi ((ae_restrict_mem measurableSet_Icc).mono hWi) hHt hWt hG hSlice

/-- The stronger bound implies the printed `ε`-dependence with the same
absolute coefficient for every positive parameter. -/
theorem curvature_bound_for_all_parameters_of_annular_average {A D g : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hBound : A ≤ 8 * Real.pi * g + integralCurvatureConstant * D) :
    ∀ ε : ℝ, 0 < ε →
      (1 - ε) * A ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε := by
  intro ε hε
  have hCD : 0 ≤ integralCurvatureConstant * D := mul_nonneg integralCurvatureConstant_pos.le hD
  by_cases hε₁ : ε ≤ 1
  · have hRatio : integralCurvatureConstant * D ≤ integralCurvatureConstant * D / ε := by
      rw [le_div_iff₀ hε]
      exact (mul_le_mul_of_nonneg_left hε₁ hCD).trans_eq (mul_one _)
    exact ((mul_le_of_le_one_left hA (by linarith)).trans hBound).trans (add_le_add_right hRatio _)
  · calc
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hε₁]) hA
      _ ≤ _ := add_nonneg (by positivity) (div_nonneg hCD hε.le)

end LeanGeometry.Ilmanen1995
