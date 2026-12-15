module

public import LeanGeometry.Ilmanen1995.PerturbedGaussianWindow
public import LeanGeometry.Ilmanen1995.CurvatureSliceZoomTransport
public import LeanGeometry.Ilmanen1995.ParabolicShrinkerDefect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Global and local shrinker defects of parabolically rescaled slices -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Huisken1990
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [FiniteDimensional ℝ E]

namespace ProperImmersedSurfaceSlice

/-- At a negative zoom time the all-space Gaussian defect gains exactly
the square of the parabolic scale. This equality also holds for
infinite integrals. -/
public theorem gaussianDefectLIntegral_parabolicZoom (S : ProperImmersedSurfaceSlice M E)
    (y : E) (T : ℝ) {k t : ℝ} (hk : 0 < k) (ht : t < 0) :
    (S.parabolicZoom y hk).gaussianDefectLIntegral 0 0 t =
      ENNReal.ofReal (k ^ 2) * S.gaussianDefectLIntegral y T (T+k^2*t) := by
  have hp : (S.parabolicZoom y hk).tangentPlane = S.tangentPlane :=
    materialSurfacePlane_ambient_smul_sub S.charts S.inverse S.cover S.position S.frameIndependent
      _ (inv_ne_zero hk.ne') y
  have hT : (2 * (0 - t))⁻¹ * k⁻¹ = k * (2 * (T - (T+k^2*t)))⁻¹ := by
    rw [show T - (T+k^2*t) = k^2 * (0-t) by ring]
    field_simp
  let V := S.parabolicZoom y hk
  have h (x : M) :
      gaussianDefectIntegrand 0 t (V.position x-0) (V.meanCurvature x)
        (V.position x-0 - (V.tangentPlane x).val (V.position x-0)) =
      (k^2*k^2) * gaussianDefectIntegrand T (T+k^2*t) (S.position x-y) (S.meanCurvature x)
        (S.position x-y - (S.tangentPlane x).val (S.position x-y)) := by
    unfold gaussianDefectIntegrand
    rw [show V.tangentPlane = _ from hp,show V.meanCurvature x = _ from
      S.meanCurvature_parabolicZoom y hk x,
      show V.position x = k⁻¹ • (S.position x-y) from rfl,sub_zero,
      backwardGaussian_two_parabolic_time T hk _ ht,map_smul,← smul_sub,smul_smul,hT,
      mul_smul,← smul_add,norm_smul,Real.norm_of_nonneg hk.le,mul_pow]
    ring
  unfold gaussianDefectLIntegral
  rw [show (S.parabolicZoom y hk).area = ENNReal.ofReal (k⁻¹^2) • S.area from rfl,
    lintegral_smul_measure,smul_eq_mul]
  dsimp only [V] at h
  simp_rw [h,ENNReal.ofReal_mul (show 0 ≤ k^2*k^2 by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_assoc,← mul_pow,inv_mul_cancel₀ hk.ne',one_pow,one_mul]

/-- A single all-space weighted bound controls the unweighted defect
on every fixed spatial ball in a compact negative time window. -/
public theorem defectLIntegral_le_gaussian [OpensMeasurableSpace M]
    (S : ProperImmersedSurfaceSlice M E) {t a b : ℝ} (hb : b < 0) (ht : t ∈ Icc a b) (R : ℝ) :
    S.defectLIntegral (-t) R ≤
      ENNReal.ofReal ((backwardGaussianTwoLower a b R)⁻¹) * S.gaussianDefectLIntegral 0 0 t := by
  have hK := backwardGaussianTwoLower_pos (b := b) (ht.1.trans_lt (ht.2.trans_lt hb)) R
  unfold defectLIntegral gaussianDefectLIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono'
    (Measure.restrict_le_self (s := S.preimageBall R) (μ := S.area)) le_rfl)
  apply setLIntegral_mono' (S.proper.continuous.isOpen_preimage _ Metric.isOpen_ball).measurableSet
  intro x hx
  have hR : ‖S.position x‖ < R := by
    simpa only [preimageBall,mem_preimage,Metric.mem_ball,dist_zero_right] using hx
  have hL := backwardGaussianTwoLower_le hb ht hR.le
  have hA := mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hK.le)
  rw [inv_mul_cancel₀ hK.ne'] at hA
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hK.le)]
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianDefectIntegrand,sub_zero,zero_sub]
  rw [← mul_assoc]
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hA (sq_nonneg (‖S.residual (-t) x‖)))

end ProperImmersedSurfaceSlice

/-- Deduce local defect convergence from the weighted assertion in (21)
even when the times are only known to converge to a negative time. -/
public theorem tendsto_defectLIntegral_of_gaussian [OpensMeasurableSpace M]
    (S : ℕ → ProperImmersedSurfaceSlice M E) {t : ℕ → ℝ} {s : ℝ} (hs : s < 0)
    (ht : Tendsto t atTop (𝓝 s))
    (h : Tendsto (fun j ↦ (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0))
    (R : ℝ) : Tendsto (fun j ↦ (S j).defectLIntegral (-t j) R) atTop (𝓝 0) := by
  obtain ⟨b,hsb,hb⟩ := exists_between hs
  obtain ⟨a,ha⟩ := exists_lt s
  let C := ENNReal.ofReal ((backwardGaussianTwoLower a b R)⁻¹)
  have hB : Tendsto (fun j ↦ C * (S j).gaussianDefectLIntegral 0 0 (t j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.mul (tendsto_const_nhds (x := C)) (Or.inr ENNReal.zero_ne_top)
        h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [ht.eventually (Icc_mem_nhds ha hsb)] with j hj
  exact (S j).defectLIntegral_le_gaussian hb hj R

end LeanGeometry.Ilmanen1995
