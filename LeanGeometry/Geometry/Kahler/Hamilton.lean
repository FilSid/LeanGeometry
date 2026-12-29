module

public import LeanGeometry.Geometry.Kahler.HamiltonLocal
public import LeanGeometry.Geometry.Kahler.ProductScalar
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.VolumeVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Hamilton identity at arbitrary scale

Let L be the log determinant and A the gradient in one chart. The potential
f − L has complex Hessian aω. Variation along iA determines its derivative
in that direction by the imaginary part of the trace of the holomorphic
Jacobian. Variation along A identifies the corrected real part with the
energy plus twice the complex scalar, up to a constant.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter Set
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Evaluate the complex trace defining the scalar in any holomorphic chart. -/
theorem IsPositiveForm.scalar_apply (hw : IsPositiveForm w) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) :
    hw.scalar (e.val.symm z) = ((metricMatrix w e z)⁻¹ * metricMatrix hw.ricci e z).trace.re := by
  let g := achart V (e.val.symm z)
  have hg : e.val.symm z ∈ g.val.source := mem_chart_source _ _
  let J := LinearMap.toMatrix' (fderiv ℂ (g.val ∘ e.val.symm) z).toLinearMap
  have hJ : IsUnit J.det := by
    have h := (hw.posDef e hz).det_pos.ne'
    rw [metricMatrix_change w e g hz hg, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  change ((metricMatrix w g (g.val (e.val.symm z)))⁻¹ *
    metricMatrix hw.ricci g (g.val (e.val.symm z))).trace.re = _
  rw [metricMatrix_change w e g hz hg, metricMatrix_change hw.ricci e g hz hg]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ', ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]

private noncomputable def jacTrace (A : V → V) (z : V) : ℂ :=
  (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace

private theorem jacTrace_diff {A : V → V} {z : V} (ha : ContDiffAt ℂ ω A z) :
    DifferentiableAt ℂ (jacTrace A) z := by
  have hd := (ha.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
  change DifferentiableAt ℂ (fun y ↦ ∑ i : Fin n, fderiv ℂ A y (Pi.single i 1) i) z
  exact DifferentiableAt.fun_sum fun i _ ↦
    differentiableAt_pi.mp (hd.clm_apply (differentiableAt_const (Pi.single i 1))) i

private theorem jacTrace_rotated {A : V → V} {z : V} (ha : DifferentiableAt ℂ A z) :
    (jacTrace (I • A) z).re = -(jacTrace A z).im := by
  have h : LinearMap.toMatrix' (fderiv ℂ (I • A) z).toLinearMap =
      I • LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap := by
    rw [(ha.hasFDerivAt.const_smul I).fderiv]
    rfl
  rw [jacTrace, h, trace_smul, smul_eq_mul, I_mul_re, jacTrace]

namespace IsPositiveForm

variable {a : ℝ}

private theorem divergence {f : FunR} (hw : IsPositiveForm w) (he : hw.ricci + ddC n X f = a • w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (ha : DifferentiableAt ℂ (hw.chartGradient f e) z) :
    let A := hw.chartGradient f e
    let L := fun y ↦ Real.log (metricMatrix w e y).det.re
    fderiv ℝ L z (A z) + 2 * (jacTrace A z).re = 2 * (a * n - hw.scalar (e.val.symm z)) := by
  intro A L
  let M := metricMatrix w e z
  have hi : IsUnit M.det := isUnit_iff_ne_zero.mpr (hw.posDef e hz).det_pos.ne'
  have ht := congrArg (fun b : ↥(closedForms n X) ↦ (M⁻¹ * metricMatrix b e z).trace.re) he
  rw [metricMatrix_add, Matrix.mul_add, trace_add, add_re, metricMatrix_smul,
    Matrix.mul_smul, M.nonsing_inv_mul hi, trace_smul, trace_one, Fintype.card_fin,
    Complex.smul_re, Complex.natCast_re, smul_eq_mul] at ht
  have h := hw.log_det_variation e hz ha ((2 : ℝ) • ddC n X f) (hw.gradient_cartan f e hz)
  rw [metricMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at h
  rw [hw.scalar_apply e hz]
  exact h.trans (congrArg (fun b : ℝ ↦ 2 * b) (eq_sub_of_add_eq' ht))

/-- Infinitesimal invariance of the metric volume under the rotated
gradient, in a holomorphic chart. No shrinker equation is required. -/
theorem rotated_divergence (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (ha : DifferentiableAt ℂ (hw.chartGradient f e) z) :
    let A := hw.chartGradient f e
    let L := fun y ↦ Real.log (metricMatrix w e y).det.re
    fderiv ℝ L z (I • A z) = 2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im := by
  intro A L
  change fderiv ℝ L z (I • A z) = 2 * (jacTrace A z).im
  have h0 : metricMatrix (0 : ↥(closedForms n X)) e z = 0 := by
    apply metricMatrix_eq_of_eval
    intro u v
    rw [zero_mulVec, dotProduct_zero, zero_im, mul_zero]
    rfl
  have h := hw.log_det_variation e hz (ha.const_smul I) 0 (hw.rotated_gradient_cartan f e hz)
  change fderiv ℝ L z (I • A z) + 2 * (jacTrace (I • A) z).re = _ at h
  rw [h0, Matrix.mul_zero, trace_zero, zero_re, jacTrace_rotated ha] at h
  linarith only [h]

private theorem hamilton_deriv {f : FunR} (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    HasFDerivAt (fun y ↦ hw.gradientSq f (e.val.symm y) -
      2 * (a * n - hw.scalar (e.val.symm y)) - 2 * (a * f (e.val.symm y)))
      (0 : V →L[ℝ] ℝ) z := by
  let A := hw.chartGradient f e
  let L := fun y ↦ Real.log (metricMatrix w e y).det.re
  let F := f ∘ e.val.symm
  have hL (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 L y :=
    ((Complex.reCLM.contDiff.contDiffAt.comp y (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne').of_le (by simp)
  have hF (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 F y :=
    (smooth_in_chart f e hy).of_le (by simp)
  have hs (y) (hy : y ∈ e.val.target) (u : V) :
      fderiv ℝ (F - L) y u = fderiv ℝ F y u - fderiv ℝ L y u := by
    rw [fderiv_sub ((hF y hy).differentiableAt two_ne_zero)
      ((hL y hy).differentiableAt two_ne_zero)]
    rfl
  have hi : ∀ᶠ y in 𝓝 z, fderiv ℝ (F - L) y (I • A y) = 2 * (-(jacTrace A) y).im := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have hr := hw.rotated_divergence f e hy ((hA e y hy).differentiableAt (by simp))
    change fderiv ℝ L y (I • A y) = 2 * (jacTrace A y).im at hr
    rw [hs y hy, hw.chartGradient_rotated_zero f e hy, hr, neg_im]
    ring
  have hb (v : V) : localDDC (F - L) z ![A z,I • v] = fderiv ℝ (a • F) z v := by
    have hh := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![A z,I • v]) he
    change hw.ricci.val e z ![A z,I • v] + (ddC n X f).val e z ![A z,I • v] =
      a * w.val e z ![A z,I • v] at hh
    rw [hw.ricci_apply e hz, ddC_apply f e hz, hw.chartGradient_pairing f e hz,
      ContinuousAlternatingMap.neg_apply] at hh
    rw [localDDC_sub (hF z hz) (hL z hz), ContinuousAlternatingMap.sub_apply,
      sub_eq_add_neg, add_comm, fderiv_const_smul_field]
    exact hh
  have hh := hasFDerivAt_zero_of_rotated_identity (p := F - L) ((hF z hz).sub (hL z hz))
    (((hF z hz).differentiableAt two_ne_zero).const_smul a)
    ((hA e z hz).differentiableAt (by simp)) (jacTrace_diff (hA e z hz)).neg hi hb
  apply hh.congr_of_eventuallyEq
  filter_upwards [e.val.open_target.eventually_mem hz] with y hy
  have hd := hw.divergence he e hy ((hA e y hy).differentiableAt (by simp))
  rw [hs y hy, hw.gradientSq_apply f e hy, hw.chartGradient_pairing f e hy, ← hd]
  simp only [Pi.neg_apply, neg_re, Pi.smul_apply, smul_eq_mul, F, L,
    Function.comp_apply]
  ring

/-- Hamilton's conserved quantity is locally constant, even if different
components require different shifts of the soliton potential. -/
theorem isLocallyConstant_hamilton {f : FunR} (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    IsLocallyConstant (fun x ↦ hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x) := by
  let H (x : X) := hw.gradientSq f x - 2 * (a * n - hw.scalar x) - 2 * (a * f x)
  have hl : IsLocallyConstant H := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp e.val.open_target _ (e.val.map_source hx)
    filter_upwards [e.val.open_source.eventually_mem hx,
      (e.val.continuousAt hx).eventually (Metric.ball_mem_nhds (e.val x) hr)] with y hy hy'
    have hd (z) (hz : z ∈ Metric.ball (e.val x) r) :
        HasFDerivAt (H ∘ e.val.symm) (0 : V →L[ℝ] ℝ) z := hw.hamilton_deriv he hA e (hs hz)
    have hh := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hd z hz).fderiv) hy' (Metric.mem_ball_self hr)
    simpa only [Function.comp_apply, e.val.left_inv hy, e.val.left_inv hx] using hh
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  filter_upwards [hl.eventually_eq x] with y hy
  unfold H at hy
  linarith only [hy]

/-- Hamilton's conserved quantity with no normalization of the potential.
The complex scalar has coefficient two in the real identity. -/
theorem hamilton_identity [PreconnectedSpace X] {f : FunR} (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w)
    (hA : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ C : ℝ, ∀ x, hw.gradientSq f x + 2 * hw.scalar x - 2 * a * f x = C := by
  obtain ⟨C, hC⟩ := (hw.isLocallyConstant_hamilton he hA).exists_eq_const
  exact ⟨C, congrFun hC⟩

end IsPositiveForm
/-- Constant scalar curvature gives the affine energy identity without
any normalization of f or a hypothesis on the gradient flow. -/
theorem IsKahlerRicciShrinker.affine_gradientSq [T3Space X] [PreconnectedSpace X]
    {f : FunR} {a s : ℝ} (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s) :
    ∃ c : ℝ, ∀ x, hs.positive.gradientSq f x = 2 * a * f x - c := by
  obtain ⟨C,hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  refine ⟨2 * s - C, fun x ↦ ?_⟩
  have h := hC x
  rw [hc] at h
  linarith only [h]

end LeanGeometry.Kahler
