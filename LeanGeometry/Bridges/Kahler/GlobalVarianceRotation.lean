module

public import LeanGeometry.Bridges.Kahler.FiberVarianceStokes
import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Kahler.GradientCartan

/-! # Integration along a Hamiltonian field

The rotated gradient preserves the metric volume. For an arbitrary
invariant positive density the same cancellation holds for derivatives
of compactly supported real functions.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex MeasureTheory Filter
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private theorem rotated_trace (hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := I • hw.chartGradient f e
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap +
      fderiv ℝ (Real.log ∘ hw.volume.density e) z (U z) = 0 := by
  intro U
  have h := realTrace_of_metric_pairing (B := -fderiv ℝ (metricMatrix w e) z (U z))
    (hw.posDef e hz) (fderiv ℝ U z)
  have he := h (by
    intro u v
    have hc := hw.rotated_gradient_cartan f e hz u v
    dsimp only at hc
    rw [fderiv_form_eval w e hz, metricMatrix_eval w e hz, metricMatrix_eval w e hz] at hc
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_im]
    dsimp only [U]
    linarith only [hc])
  have hh : Real.log ∘ hw.volume.density e =ᶠ[𝓝 z] fun y ↦ Real.log (metricMatrix w e y).det.re :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ congrArg Real.log (hw.volume_apply e hy)
  rw [Matrix.mul_neg, trace_neg, ← hw.log_det_fderiv e hz] at he
  have hr := congrArg Complex.re he
  rw [neg_re, ofReal_re, ofReal_re] at hr
  rw [hh.fderiv_eq]
  linarith only [hr]

private theorem rotated_test_divergence (hw : IsPositiveForm w) (f t : FunR)
    (Ω : PositiveVolume n X) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hi : fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z (I • hw.chartGradient f e z) = 0) :
    let U := I • hw.chartGradient f e
    2 * (fiberDivergence (Real.log ∘ Ω.density e) ((t ∘ e.val.symm) • U) z).re =
      fderiv ℝ (t ∘ e.val.symm) z (U z) := by
  intro U
  have ht := (smooth_in_chart t e hz).differentiableAt (by simp)
  have hu : DifferentiableAt ℝ U z :=
    ((hw.chartGradient_smooth f e hz).differentiableAt (by simp)).const_smul I
  have h : (fderiv ℝ ((t ∘ e.val.symm) • U) z).toLinearMap =
      t (e.val.symm z) • (fderiv ℝ U z).toLinearMap +
        (fderiv ℝ (t ∘ e.val.symm) z).toLinearMap.smulRight (U z) := by
    rw [(ht.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
    rfl
  have he : volumeLogRatio Ω hw.volume ∘ e.val.symm =ᶠ[𝓝 z]
      (Real.log ∘ Ω.density e) - (Real.log ∘ hw.volume.density e) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ logDensityDiff_chart Ω hw.volume e hy
  rw [he.fderiv_eq, fderiv_sub ((volume_log_smooth Ω e hz).differentiableAt (by simp))
    ((volume_log_smooth hw.volume e hz).differentiableAt (by simp)), _root_.sub_apply] at hi
  rw [two_mul_fiberDivergence_re, h, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    show ((t ∘ e.val.symm) • U) z = t (e.val.symm z) • U z from rfl,
    map_smul, smul_eq_mul]
  change fderiv ℝ (Real.log ∘ Ω.density e) z (U z) -
    fderiv ℝ (Real.log ∘ hw.volume.density e) z (U z) = 0 at hi
  rw [sub_eq_zero.mp hi]
  have hr := hw.rotated_trace f e hz
  change LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap + _ = 0 at hr
  rw [eq_neg_of_add_eq_zero_left hr]
  change t (e.val.symm z) * (-fderiv ℝ (Real.log ∘ hw.volume.density e) z (U z)) +
    fderiv ℝ (t ∘ e.val.symm) z (U z) + t (e.val.symm z) * _ = _
  ring

variable [T2Space X] [SigmaCompactSpace X]

/-- Integrating the derivative along J∇f against an invariant volume gives zero. -/
theorem integral_rotated_gradient_eq_zero (hw : IsPositiveForm w) (f : FunR)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (t : FunR) (ht : HasCompactSupport (t : X → ℝ)) :
    (∫ x, let e := achart V x
          fderiv ℝ (t ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x))
      ∂(hw.measureOfVolume Ω)) = 0 := by
  let Z (e : Chart n X) (z : V) := t (e.val.symm z) • (I • hw.chartGradient f e z)
  have hZ : IsSmoothChartField Z := by
    refine ⟨fun e z hz ↦ (smooth_in_chart t e hz).smul
      ((contDiffAt_const (c := I)).smul (hw.chartGradient_smooth f e hz)), ?_⟩
    intro e q z hz hx
    simp only [Z, ← Complex.coe_smul, map_smul,
      hw.chartGradient_change f e q hz hx, q.val.left_inv hx]
  obtain ⟨hD, hd⟩ := hw.integral_fiberDivergence_of_support_subset Ω hZ ht (by
    intro e z _ hx
    simp only [Z, image_eq_zero_of_notMem_tsupport hx, zero_smul])
  have h : 2 * ∫ x, RCLike.re (fiberDivergenceOn Ω Z x) ∂(hw.measureOfVolume Ω) = (0 : ℝ) := by
    rw [integral_re hD, hd, RCLike.zero_re, mul_zero]
  rw [← integral_const_mul] at h
  refine Eq.trans (integral_congr_ae ?_) h
  exact ae_of_all _ fun x ↦ (hw.rotated_test_divergence f t Ω (achart V x)
    ((achart V x).val.map_source (mem_chart_source V x)) (hi x)).symm

end LeanGeometry.Kahler.IsPositiveForm
