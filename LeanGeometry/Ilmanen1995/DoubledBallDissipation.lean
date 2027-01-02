module

public import LeanGeometry.Ilmanen1995.SlicewiseCylinderBounds
import all LeanGeometry.Ilmanen1995.SlicewiseCylinderBounds
import all LeanGeometry.Ilmanen1995.NativeGaussianWindow
import LeanGeometry.Ilmanen1995.SlicewiseGaussianDefect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean curvature on the doubled spatial ball via the Gaussian defect

Ilmanen (1995), pp. 5 and 11. In the application of (8) to Theorem 4 the
ball has radius `2*r` but the time window has length `r^2`. Apply (2) with
pole time `t+r^2` and use (7) for the normal displacement term.
-/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]
    [TopologicalSpace M] [ChartedSpace Plane M] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace M]

private theorem meanCurvature_le_gaussian_defect_on_doubled_ball
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r t s D : ℝ} (hr : 0 < r)
    (hs : s ∈ Icc (t-r^2) t)
    (hArea : S.area (S.position ⁻¹' Metric.ball y (2*r)) ≤
      ENNReal.ofReal (gaussianBallGrowthConstant * D * (2*r)^2)) :
    (∫⁻ x in S.position ⁻¹' Metric.ball y (2*r), ENNReal.ofReal (‖S.meanCurvature x‖ ^ 2)
      ∂S.area) ≤ ENNReal.ofReal (16 * Real.pi * Real.exp 1 * r^2) *
        S.gaussianDefectLIntegral y (t+r^2) s + ENNReal.ofReal (8 * gaussianBallGrowthConstant * D) := by
  let B := S.position ⁻¹' Metric.ball y (2*r)
  let c := 16 * Real.pi * Real.exp 1 * r^2
  let w (x : M) := gaussianDefectIntegrand (t+r^2) s (S.position x-y) (S.meanCurvature x)
    (surfaceVarifoldNormalPosition (S.position x-y,S.tangentPlane x))
  have hB : MeasurableSet B := (Metric.isOpen_ball.preimage S.proper.continuous).measurableSet
  have hc : 0 ≤ c := by unfold c; positivity
  refine (setLIntegral_mono' hB (g := fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (w x) +
    ENNReal.ofReal (2 * (r^2)⁻¹)) ?_).trans ?_
  · intro x hx
    have hx' : ‖S.position x-y‖ < 2*r := by
      simpa only [B,mem_preimage,Metric.mem_ball,dist_eq_norm] using hx
    rw [← ENNReal.ofReal_mul hc]
    exact (ENNReal.ofReal_le_ofReal (norm_mean_sq_le_backwardGaussian_defect hr hs hx'.le
      (norm_surfaceVarifoldNormalPosition_le (S.position x-y,S.tangentPlane x))
      (S.meanCurvature x))).trans ENNReal.ofReal_add_le
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const]
  refine add_le_add (mul_le_mul_right (setLIntegral_le_lintegral B _) _) ?_
  refine (mul_le_mul_right hArea _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (r^2)⁻¹)]
  congr 1
  field_simp
  ring

variable [T2Space M] [SecondCountableTopology M] [IsManifold IP ∞ M]
    [MeasurableSpace E] [BorelSpace E]

/-- The mean curvature estimate (8) on a doubled ball via the normalized
Gaussian defect. Only the initial area ratios at the given center enter.
The estimate includes a window ending at the possibly singular time `T`. -/
public theorem doubled_ball_mean_curvature_of_gaussian_defect
    (F : ℝ × M → E) {T : ℝ}
    (hF : ContMDiffOn ((IR).prod IP) 𝓘(ℝ, E) ∞ F (Ico 0 T ×ˢ univ))
    (hImm : ∀ s ∈ Ico 0 T, ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun w ↦ F (s,w)) x))
    (hProper : ∀ s ∈ Ico 0 T, IsProperMap (fun x ↦ F (s,x)))
    (hFlow : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u ↦ F (u,x))
      (materialImmersionMeanCurvature (fun w ↦ F (s,w)) x) s)
    (y : E) {D : ℝ} (hD : 0 ≤ D)
    (hInitial : ∀ q > 0, smoothFlowArea F hF 0 ((fun x ↦ F (0,x)) ⁻¹' Metric.ball y q)
      ≤ ENNReal.ofReal (D * Real.pi * q ^ 2))
    {t r : ℝ} (hr : 0 < r) (hTime : 0 ≤ t - r ^ 2) (ht : t ≤ T) :
    (∫⁻ s in Ico (t-r^2) t, ∫⁻ x in (fun w ↦ F (s,w)) ⁻¹' Metric.ball y (2*r),
      ENNReal.ofReal (‖materialImmersionMeanCurvature (fun w ↦ F (s,w)) x‖ ^ 2)
        ∂smoothFlowArea F hF s) ≤
      ENNReal.ofReal ((16 * Real.pi * Real.exp 1 + 8 * gaussianBallGrowthConstant) * D * r^2) := by
  rcases isEmpty_or_nonempty M with he | hn
  · simp [Measure.eq_zero_of_isEmpty]
  have hat := sub_lt_self t (sq_pos_of_pos hr)
  have htτ := lt_add_of_pos_right t (sq_pos_of_pos hr)
  obtain ⟨S,hS⟩ := exists_smooth_slices F hF hImm hProper (hTime.trans_lt (hat.trans_le ht))
  let P (s : ℝ) := (S s).gaussianDefectLIntegral y (t+r^2) s
  have hBudget : (∫⁻ s in Ico (t-r^2) t, P s) ≤ ENNReal.ofReal D := by
    apply setLIntegral_Ico_le_of_prefixes hat
    intro b hb
    have hW := gaussian_window_of_slicewise_proper_flow F hF hImm hProper hFlow y hD hInitial
      S hS hTime hb.1.le (hb.2.trans_le ht) (hb.2.trans htτ)
    exact (le_add_left le_rfl).trans (hW.trans (gaussian_mass_and_dissipation_of_slicewise_proper_flow
      F hF hImm hTime le_rfl (hat.trans htτ) (hat.trans_le ht) hProper hFlow y hD hInitial).1)
  have hArea := (area_and_meanCurvature_of_slicewise_proper_flow F hF hImm hProper hFlow y
    hD hInitial hr hTime ht).1
  refine (setLIntegral_mono' measurableSet_Ico (g := fun s ↦
    ENNReal.ofReal (16 * Real.pi * Real.exp 1 * r^2) * P s +
      ENNReal.ofReal (8 * gaussianBallGrowthConstant * D)) ?_).trans ?_
  · intro s hs
    have hsT : s ∈ Ico 0 T := ⟨hTime.trans hs.1,hs.2.trans_le ht⟩
    obtain ⟨hX,hH,hμ⟩ := hS s hsT
    rw [← hμ, ← hH, ← hX]
    refine meanCurvature_le_gaussian_defect_on_doubled_ball (S s) y hr ⟨hs.1,hs.2.le⟩ ?_
    rw [hμ,hX]
    exact hArea s hsT _ (by positivity)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_const, Real.volume_Ico, sub_sub_cancel]
  refine (add_le_add (mul_le_mul_right hBudget _) le_rfl).trans_eq ?_
  have hC : 0 ≤ gaussianBallGrowthConstant := by unfold gaussianBallGrowthConstant; positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end LeanGeometry.Ilmanen1995
