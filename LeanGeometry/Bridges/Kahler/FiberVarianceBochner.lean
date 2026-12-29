module

public import LeanGeometry.Bridges.Kahler.FiberVarianceIBP
public import LeanGeometry.Geometry.Kahler.FiberVarianceBochnerLocal
public import LeanGeometry.Geometry.Kahler.FiberVarianceCoordinates
import Mathlib.Tactic.Linarith

/-! # The curvature inequality from complex Bochner differentiation

For any smooth positive volume, the weighted Laplacian squared plus
a divergence dominates the curvature of the volume on the complex
gradient. The inequality holds for any sign of the curvature.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Manifold ComplexOrder ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

/-- The Ricci matrix of a positive volume is the negative Levi matrix of its log density. -/
theorem ricciVolume_matrix_levi (Ω : PositiveVolume n X) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    metricMatrix (ricciVolume Ω) e z =
      -leviMatrix (fderiv ℝ (fderiv ℝ (Real.log ∘ Ω.density e)) z) := by
  refine metricMatrix_eq_of_eval _ _ fun u v ↦ ?_
  rw [ricciVolume_apply Ω e hz, localDDC, ContinuousAlternatingMap.neg_apply,
    extDeriv_dC_eq ((volume_log_smooth Ω e hz).of_le (by simp)),
    neg_mulVec, dotProduct_neg, dotProduct_leviMatrix, Complex.neg_im, mul_neg]

namespace IsPositiveForm

/-- The field whose divergence integrates away in the curvature bound. -/
@[expose] noncomputable def fiberBochnerField (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) (u : FunC) (e : Chart n X) (z : V) : V :=
  conj (hw.fiberLaplacian Ω u (e.val.symm z)) • hw.chartBarGradient u e z +
    barAcceleration (hw.chartBarGradient u e) z

variable [T2Space X]

/-- The Bochner field has smooth local representatives that agree under chart changes. -/
theorem smooth_fiberBochnerField (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (u : FunC) :
    IsSmoothChartField (hw.fiberBochnerField Ω u) := by
  let F : FunC := ⟨hw.fiberLaplacian Ω u, hw.smooth_fiberLaplacian Ω u⟩
  have h := hw.isSmoothChartField_conj_barGradient F u
  have ha := (hw.isSmoothChartField_barGradient u).barAcceleration_field
  refine ⟨fun e z hz ↦ (h.smooth e z hz).add (ha.smooth e z hz), ?_⟩
  intro e q z hz hx
  rw [fiberBochnerField, map_add]
  exact congrArg₂ (· + ·) (h.change e q z hz hx) (ha.change e q z hz hx)

private theorem first_divergence (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let L := Real.log ∘ Ω.density e
    let F := hw.fiberLaplacian Ω u ∘ e.val.symm
    let Z := hw.chartBarGradient u e
    (fiberDivergence L (fun y ↦ conj (F y) • Z y) z).re =
      -‖F z‖ ^ 2 - (star (Z z) ⬝ᵥ barCoeffs (fiberDivergence L Z) z).re := by
  intro L F Z
  let t : FunC := ⟨hw.fiberLaplacian Ω u, hw.smooth_fiberLaplacian Ω u⟩
  have hf : DifferentiableAt ℝ F z :=
    (smooth_complex_in_chart t e hz).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ Z z := (hw.chartBarGradient_smooth u e hz).differentiableAt (by simp)
  have he : F =ᶠ[𝓝 z] -(fiberDivergence L Z) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ hw.fiberLaplacian_apply Ω u e hy
  have hb : barCoeffs F z = -barCoeffs (fiberDivergence L Z) z := by
    funext i
    simp only [barCoeffs, wirtingerBar, he.fderiv_eq (𝕜 := ℝ), fderiv_neg,
      _root_.neg_apply, Pi.neg_apply, smul_neg, ← neg_add]
  have h : fiberDivergence L Z z = -(F z) := by rw [he.self_of_nhds, Pi.neg_apply, neg_neg]
  rw [fiberDivergence_conj_smul L hf hZ, h, mul_neg, ← Complex.normSq_eq_conj_mul_self,
    Matrix.star_dotProduct (barCoeffs F z), hb, dotProduct_neg, Complex.star_def,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.conj_re, Complex.neg_re, sub_eq_add_neg]

/-- Pointwise weighted Bochner bound for the curvature of the supplied volume. -/
theorem fiberBochner_bound (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let Z := hw.chartBarGradient u e
    (star (Z z) ⬝ᵥ (metricMatrix (ricciVolume Ω) e z *ᵥ Z z)).re ≤
      ‖hw.fiberLaplacian Ω u (e.val.symm z)‖ ^ 2 +
        (fiberDivergence (Real.log ∘ Ω.density e) (hw.fiberBochnerField Ω u e) z).re := by
  intro Z
  let L := Real.log ∘ Ω.density e
  let F : FunC := ⟨hw.fiberLaplacian Ω u, hw.smooth_fiberLaplacian Ω u⟩
  let Y (y : V) := conj (F (e.val.symm y)) • Z y
  have hY : DifferentiableAt ℝ Y z :=
    ((hw.isSmoothChartField_conj_barGradient F u).smooth e z hz).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (barAcceleration Z) z :=
    ((hw.isSmoothChartField_barGradient u).barAcceleration_field.smooth e z hz).differentiableAt
      (by simp)
  have hL : ContDiffAt ℝ 2 L z := (volume_log_smooth Ω e hz).of_le (by simp)
  have hZ : ContDiffAt ℝ 2 Z z := (hw.chartBarGradient_smooth u e hz).of_le (by simp)
  have ht := (Complex.nonneg_iff.mp (hw.barGradient_bochner_nonneg u e hz)).1
  have hy : (fiberDivergence L Y z).re =
      -‖hw.fiberLaplacian Ω u (e.val.symm z)‖ ^ 2 -
        (star (Z z) ⬝ᵥ barCoeffs (fiberDivergence L Z) z).re :=
    hw.first_divergence Ω u e hz
  change _ ≤ _ + (fiberDivergence L (Y + barAcceleration Z) z).re
  rw [ricciVolume_matrix_levi Ω e hz, neg_mulVec, dotProduct_neg, Complex.neg_re,
    fiberDivergence_add L hY ha, Complex.add_re, hy, fiberDivergence_barAcceleration hL hZ,
    Complex.add_re, Complex.sub_re]
  change 0 ≤ (barJacobian Z z * (barJacobian Z z)ᵀᴴ).trace.re at ht
  linarith only [ht]

end IsPositiveForm
end LeanGeometry.Kahler
