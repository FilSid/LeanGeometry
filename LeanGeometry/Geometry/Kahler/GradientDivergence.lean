module

public import LeanGeometry.Geometry.Kahler.GradientPairing
public import LeanGeometry.Geometry.Kahler.TraceDivergence
import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! # Divergence of a localized real gradient

The gradient need not be holomorphic. Its real divergence contains the
coefficient derivative of log det(g), which cancels when contracting the
Lie derivative of ω. The derivative of the localization contributes one
rank-one endomorphism.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix Complex
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem gradient_trace (hw : IsPositiveForm w) (p : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := hw.chartGradient p e
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap +
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) =
      2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re := by
  intro U
  let b := (2 : ℝ) • ddC n X p
  have h := realTrace_of_metric_pairing (B := metricMatrix b e z -
    fderiv ℝ (metricMatrix w e) z (U z)) (hw.posDef e hz) (fderiv ℝ U z)
  have he := h (by
    intro u v
    have hc := hw.gradient_cartan p e hz u v
    change b.val e z ![u,v] = fderiv ℝ (w.val e) z (U z) ![u,v] +
      w.val e z ![fderiv ℝ U z u,v] + w.val e z ![u,fderiv ℝ U z v] at hc
    rw [metricMatrix_eval b e hz, fderiv_form_eval w e hz,
      metricMatrix_eval w e hz, metricMatrix_eval w e hz] at hc
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_im]
    linarith only [hc])
  rw [Matrix.mul_sub, trace_sub, ← hw.log_det_fderiv e hz, show b = (2 : ℝ) • ddC n X p from rfl,
    metricMatrix_smul, Matrix.mul_smul, trace_smul] at he
  have hr := congrArg Complex.re he
  rw [sub_re, Complex.smul_re, ofReal_re, ofReal_re, smul_eq_mul] at hr
  linarith only [hr]

/-- The real density divergence of t∇p in any holomorphic chart. -/
theorem scaledGradient_divergence (hw : IsPositiveForm w) (t p : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := fun y ↦ t (e.val.symm y) • hw.chartGradient p e y
    LinearMap.trace ℝ V (fderiv ℝ U z).toLinearMap +
        fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (U z) =
      t (e.val.symm z) * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
        hw.gradientPair t p (e.val.symm z) := by
  intro U
  have ht := (smooth_in_chart t e hz).differentiableAt (by simp)
  have hp := (hw.chartGradient_smooth p e hz).differentiableAt (by simp)
  have h : (fderiv ℝ U z).toLinearMap =
      t (e.val.symm z) • (fderiv ℝ (hw.chartGradient p e) z).toLinearMap +
        (fderiv ℝ (t ∘ e.val.symm) z).toLinearMap.smulRight (hw.chartGradient p e z) := by
    rw [show U = (t ∘ e.val.symm) • hw.chartGradient p e from rfl,
      (ht.hasFDerivAt.smul hp.hasFDerivAt).fderiv]
    rfl
  rw [h, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ← hw.gradient_trace p e hz, hw.gradientPair_apply t p e hz]
  dsimp [U]
  rw [map_smul, smul_eq_mul]
  ring

end LeanGeometry.Kahler.IsPositiveForm
