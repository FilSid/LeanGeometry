module

public import LeanGeometry.Ilmanen1995.ScaledLocalCurvature
public import LeanGeometry.Ilmanen1995.DoubledBallDissipation
public import LeanGeometry.Ilmanen1995.CurvatureParameterAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ilmanen (1995), Theorem 4 by integration of (10)

Equation (11) on p. 6, following the derivation on p. 11. For the nontrivial
range of the parameter we apply the corrected (10) with `R = 2`, using (7)
to bound the area ratios. Estimate the integral of mean curvature squared
by (2) on a doubled ball and integrate in time before removing the parameter
restriction. The standing hypothesis (6) counts material multiplicity.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

private theorem interval_energy_of_finite_average
    {A : ℝ → ℝ} {L : ℝ → ℝ≥0∞} {r t : ℝ} (hr : 0 < r)
    (hm : Measurable L) (hSlice : ∀ s ∈ Ico (t - r ^ 2) t, 0 ≤ A s ∧ L s = ENNReal.ofReal (A s))
    (hfin : (ENNReal.ofReal (r ^ 2))⁻¹ * (∫⁻ s in Ico (t - r ^ 2) t, L s) < ⊤) :
    IntervalIntegrable A volume (t - r ^ 2) t ∧
      (ENNReal.ofReal (r ^ 2))⁻¹ * (∫⁻ s in Ico (t - r ^ 2) t, L s) =
        ENNReal.ofReal ((r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)) ∧
      0 ≤ (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s) := by
  have hr₂ := sq_pos_of_pos hr
  have hat := (sub_lt_self t hr₂).le
  have h₀ : 0 ≤ᵐ[volume.restrict (Ico (t - r ^ 2) t)] A :=
    (ae_restrict_mem measurableSet_Ico).mono fun s hs ↦ (hSlice s hs).1
  have hEq : (∫⁻ s in Ico (t - r ^ 2) t, L s) =
      ∫⁻ s in Ico (t - r ^ 2) t, ENNReal.ofReal (A s) :=
    setLIntegral_congr_fun measurableSet_Ico fun s hs ↦ (hSlice s hs).2
  have hi : IntegrableOn A (Ico (t - r ^ 2) t) := by
    refine ⟨hm.ennreal_toReal.aestronglyMeasurable.congr ?_,
      (hasFiniteIntegral_iff_ofReal h₀).mpr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      exact (congrArg ENNReal.toReal (hSlice s hs).2).trans (ENNReal.toReal_ofReal (hSlice s hs).1)
    rw [← hEq]
    exact lt_top_iff_ne_top.mpr fun h ↦ hfin.ne (ENNReal.mul_eq_top.mpr
      (.inl ⟨ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top, h⟩))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat, intervalIntegral.integral_of_le hat,
    IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ico, hEq,
    ← ofReal_integral_eq_lintegral_ofReal hi h₀, ← ENNReal.ofReal_inv_of_pos hr₂,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr₂.le)]
  exact ⟨hi, rfl, mul_nonneg (inv_nonneg.mpr hr₂.le) (integral_nonneg_of_ae h₀)⟩

/-- Theorem 4, all positive parameters and half-open cylinders, including
`t = T`. For finite genus the extended average is the ordinary integral.
For infinite genus the right side is infinite. -/
public theorem theorem4_integral_curvature_via_local_estimate
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s, w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s, x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u, x))
      (materialImmersionMeanCurvature (fun w ↦ F (s, w)) x) s)
    {D : ℝ} (hD : 0 ≤ D)
    (hSix : ∀ center : E, ∀ q > 0,
      (∫⁻ z in Metric.ball center q, (Nat.card ↥((fun x ↦ F (0, x)) ⁻¹' {z}) : ℝ≥0∞) ∂μHE[2]) ≤
        ENNReal.ofReal (D * Real.pi * q ^ 2))
    (y : E) {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    let g2 : ℕ∞ := materialTwiceCappedGenus ∞ (univ : Set M)
    let A := smoothFlowBallEnergy F hF y r
    let L := smoothFlowBallLIntegral F hF y r
    let energyENNReal : ℝ≥0∞ := (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ s in Ico (t - r ^ 2) t, L s
    (∀ ε : ℝ, 0 < ε →
      ((1 - ε : ℝ) : EReal) * (energyENNReal : EReal) ≤
        ((4 * Real.pi : ℝ) : EReal) * ((g2 : ℝ≥0∞) : EReal) +
          ((integralCurvatureConstant * D / ε : ℝ) : EReal)) ∧
    (g2 ≠ ⊤ →
      let g : ℝ := (g2.toNat : ℝ) / 2
      let energy : ℝ := (r ^ 2)⁻¹ * (∫ s in (t - r ^ 2)..t, A s)
      IntervalIntegrable A volume (t - r ^ 2) t ∧
        energyENNReal = ENNReal.ofReal energy ∧
        ∀ ε > 0, (1 - ε) * energy ≤ 8 * Real.pi * g + integralCurvatureConstant * D / ε) := by
  intro g2 A L energyENNReal
  by_cases hg : g2 = ⊤
  · refine ⟨fun ε _ ↦ ?_, fun h ↦ (h hg).elim⟩
    have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [hg, ENat.toENNReal_top, EReal.coe_ennreal_top,
      EReal.mul_top_of_pos (by exact_mod_cast hpi), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have h₀ : (0 : ℝ) ∈ Ico 0 T :=
    ⟨le_rfl, (hTime.trans_lt (sub_lt_self t (sq_pos_of_pos hr))).trans_le ht⟩
  have hArea := (smoothFlowArea_eq_lintegral_fiber_card F hF h₀ (hImm 0 h₀) (hProper 0 h₀)).2.2
  have hInit : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0, x)) ⁻¹' Metric.ball y q) ≤
      ENNReal.ofReal (D * Real.pi * q ^ 2) :=
    fun q hq ↦ (hArea _ Metric.isOpen_ball.measurableSet).trans_le (hSix y q hq)
  let G := g2.toNat
  have hgG : g2 = (G : ℕ∞) := (ENat.natCast_toNat hg).symm
  let P (s : ℝ) := ∫⁻ x in (fun w ↦ F (s, w)) ⁻¹' Metric.ball y (2 * r),
    ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s, w)) x‖ ^ 2)
      ∂smoothFlowArea F hF s
  have hsub : Ico (t - r ^ 2) t ⊆ Ico 0 T := Ico_subset_Ico hTime ht
  have hGrowth := (area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper
    hFlow y hD hInit hr hTime ht).1
  have hSlice (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (s : ℝ) (hs : s ∈ Ico (t - r ^ 2) t) :
      ENNReal.ofReal (1 - ε) * L s ≤ P s +
        ENNReal.ofReal (4 * Real.pi * (G : ℝ) + 96 * gaussianBallGrowthConstant * D / ε) :=
    scaled_local_curvature_of_smoothFlowArea F hF (hsub hs) (hImm s (hsub hs))
      (hProper s (hsub hs)) y hr hD hε hε₁
      (fun R hR ↦ hGrowth s (hsub hs) R (hr.trans_le hR.1)) hgG.le
  have hMean := doubled_ball_mean_curvature_of_gaussian_defect F hF hImm hProper hFlow y
    hD hInit hr hTime ht
  obtain ⟨hfin, hAll⟩ := curvature_average_of_parameter_estimate L P hr hD G hSlice hMean
  constructor
  · intro ε hε
    have hCast : ((g2 : ℝ≥0∞) : EReal) = ((G : ℝ) : EReal) := by
      rw [hgG, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg G)]
    rw [← EReal.coe_ennreal_toReal hfin.ne, hCast, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (hAll ε hε)
  intro _
  have hLA (s : ℝ) (hs : s ∈ Ico (t - r ^ 2) t) : 0 ≤ A s ∧ L s = ENNReal.ofReal (A s) := by
    have h := smoothFlowBallLIntegral_eq_ofReal F hF (hsub hs) (hImm s (hsub hs))
      (hProper s (hsub hs)) y r
    exact ⟨h.2.1, h.2.2.1⟩
  obtain ⟨hi, he, hnn⟩ := interval_energy_of_finite_average hr
    (measurable_smoothFlowBallLIntegral_on_Ico F hF hImm hFlow y r) hLA hfin
  refine ⟨hi, he, fun ε hε ↦ ?_⟩
  have h := hAll ε hε
  rw [he, ENNReal.toReal_ofReal hnn] at h
  exact h.trans_eq (by unfold G; ring)

end LeanGeometry.Ilmanen1995
