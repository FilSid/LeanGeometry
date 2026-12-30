module

public import LeanGeometry.Bridges.Kahler.ShrinkerMomentGeneratorDivergence
public import LeanGeometry.Bridges.Kahler.ShrinkerMomentHamiltonian
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Canonical Hamiltonian of a holomorphic Killing field

Set A = −Jη. Sun–Zhang (3.2) forces u = −div_f(A)/(2a) if ∇u = A.
We construct this function first. The imaginary Jacobian identity
comes from preservation of the volume and f by η. Differentiating it
and using the soliton equation recovers ∇u = A. No topological or
curvature sign hypothesis is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

namespace IsPositiveForm

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem log_det_rotated (hw : IsPositiveForm w) (e : Chart n X) {z : V}
    (hz : z ∈ e.val.target) {A : V → V} (hA : DifferentiableAt ℂ A z)
    (hk : ∀ v p, (0 : ℝ) = fderiv ℝ (w.val e) z (I • A z) ![v,p] +
      w.val e z ![fderiv ℝ (I • A) z v,p] + w.val e z ![v,fderiv ℝ (I • A) z p]) :
    fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (I • A z) =
      2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.im := by
  have h0 : metricMatrix (0 : ↥(closedForms n X)) e z = 0 := by
    rw [← zero_smul ℝ (0 : ↥(closedForms n X)), metricMatrix_smul, zero_smul]
  have hJ : LinearMap.toMatrix' (fderiv ℂ (I • A) z).toLinearMap =
      I • LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap := by
    rw [(hA.hasFDerivAt.const_smul I).fderiv]
    rfl
  have h := hw.log_det_variation e hz (hA.const_smul I) 0 hk
  rw [Pi.smul_apply, h0, Matrix.mul_zero, trace_zero, zero_re, hJ, trace_smul,
    smul_eq_mul, I_mul_re, mul_neg, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

private theorem gradient_of_drift_divergence (hw : IsPositiveForm w)
    (he : hw.ricci + ddC n X f = a • w) (ha : a ≠ 0)
    (u : FunR) (e : Chart n X) (A : V → V)
    (hA : ∀ z ∈ e.val.target, ContDiffAt ℂ ω A z)
    (hi : ∀ z ∈ e.val.target, fderiv ℝ (f ∘ e.val.symm) z (I • A z) = 0)
    (hk : ∀ z ∈ e.val.target, ∀ v p, (0 : ℝ) = fderiv ℝ (w.val e) z (I • A z) ![v,p] +
      w.val e z ![fderiv ℝ (I • A) z v,p] + w.val e z ![v,fderiv ℝ (I • A) z p])
    (hu : ∀ z ∈ e.val.target, 2 * a * u (e.val.symm z) =
      fderiv ℝ (f ∘ e.val.symm) z (A z) -
      (fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (A z) +
        2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.re))
    {z : V} (hz : z ∈ e.val.target) : A z = hw.chartGradient u e z := by
  let J := fun y ↦ -(LinearMap.toMatrix' (fderiv ℂ A y).toLinearMap).trace
  let L := fun y ↦ Real.log (metricMatrix w e y).det.re
  let F := f ∘ e.val.symm
  let U := u ∘ e.val.symm
  have hL (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 L y :=
    ((Complex.reCLM.contDiff.contDiffAt.comp y (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne').of_le (by simp)
  have hF (y) (hy : y ∈ e.val.target) : ContDiffAt ℝ 2 F y :=
    (smooth_in_chart f e hy).of_le (by simp)
  have hs (y) (hy : y ∈ e.val.target) (v : V) :
      fderiv ℝ (F - L) y v = fderiv ℝ F y v - fderiv ℝ L y v := by
    rw [fderiv_sub ((hF y hy).differentiableAt two_ne_zero)
      ((hL y hy).differentiableAt two_ne_zero)]
    rfl
  have hJ : DifferentiableAt ℂ J z := by
    have hd := ((hA z hz).fderiv_right (m := ω) (by simp)).differentiableAt (by simp)
    change DifferentiableAt ℂ (fun y ↦ -∑ i : Fin n, fderiv ℂ A y (Pi.single i 1) i) z
    exact (DifferentiableAt.fun_sum fun i _ ↦
      differentiableAt_pi.mp (hd.clm_apply (differentiableAt_const (Pi.single i 1))) i).neg
  have hr : ∀ᶠ y in 𝓝 z, fderiv ℝ (F - L) y (I • A y) = 2 * (J y).im := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [hs y hy, hi y hy, hw.log_det_rotated e hy ((hA y hy).differentiableAt (by simp)) (hk y hy)]
    simp only [J, neg_im, mul_neg, zero_sub]
  have hzero : HasFDerivAt
      (fun y ↦ fderiv ℝ (F - L) y (A y) + 2 * (J y).re - 2 * (a • U) y)
      (0 : V →L[ℝ] ℝ) z := by
    apply (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [hs y hy, Pi.smul_apply]
    simp only [J, F, L, U, neg_re, smul_eq_mul, Function.comp_apply]
    linarith only [hu y hy]
  have hb := (hasFDerivAt_zero_iff_of_rotated_identity (p := F - L) ((hF z hz).sub (hL z hz))
    (((smooth_in_chart u e hz).differentiableAt (by simp)).const_smul a)
    ((hA z hz).differentiableAt (by simp)) hJ hr).mp hzero
  have hp (v : V) : w.val e z ![A z,I • v] = w.val e z ![hw.chartGradient u e z,I • v] := by
    have h := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![A z,I • v]) he
    change hw.ricci.val e z ![A z,I • v] + (ddC n X f).val e z ![A z,I • v] =
      a * w.val e z ![A z,I • v] at h
    rw [hw.ricci_apply e hz, ddC_apply f e hz, ContinuousAlternatingMap.neg_apply] at h
    have hd := hb v
    rw [localDDC_sub (hF z hz) (hL z hz), ContinuousAlternatingMap.sub_apply,
      sub_eq_add_neg, add_comm, fderiv_const_smul_field] at hd
    rw [hw.chartGradient_pairing u e hz]
    exact mul_left_cancel₀ ha (h.symm.trans hd)
  apply (hw.contraction_invertible e hz).injective
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![I • (-I • v 0)] := by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    exact funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [hv]
  exact hp _

private theorem drift_divergence_of_gradient (hw : IsPositiveForm w)
    (f u : FunR) (a : ℝ) (e : Chart n X) (A : V → V)
    (hg : ∀ z ∈ e.val.target, A z = hw.chartGradient u e z)
    {z : V} (hz : z ∈ e.val.target) (hA : DifferentiableAt ℂ A z) :
    2 * hw.momentOperator f a u (e.val.symm z) =
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z (A z) +
      2 * (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace.re -
      fderiv ℝ (f ∘ e.val.symm) z (A z) + 2 * a * u (e.val.symm z) := by
  have h : A =ᶠ[𝓝 z] hw.chartGradient u e :=
    (e.val.open_target.eventually_mem hz).mono hg
  have hd := hw.log_det_variation e hz (hA.congr_of_eventuallyEq h.symm)
    ((2 : ℝ) • ddC n X u) (hw.gradient_cartan u e hz)
  rw [metricMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at hd
  rw [hw.two_mul_momentOperator, hw.driftLaplacian_apply f u e hz, hw.gradientPair_apply f u e hz,
    hg z hz, h.fderiv_eq, hd]

end IsPositiveForm

/-- A holomorphic infinitesimal isometry preserving the soliton potential
has a unique normalized Hamiltonian on the original manifold. The formula
uses neither simple connectivity nor existence of a prior moment map. -/
theorem IsKahlerRicciShrinker.existsUnique_moment_of_generator [T3Space X]
    (hs : IsKahlerRicciShrinker w f a) {η : Chart n X → V → V} (hη : IsSmoothChartField η)
    (hhol : ∀ e z, z ∈ e.val.target → ContDiffAt ℂ ω (η e) z)
    (hi : ∀ e z, z ∈ e.val.target → fderiv ℝ (f ∘ e.val.symm) z (η e z) = 0)
    (hk : ∀ e z, z ∈ e.val.target → ∀ v p, (0 : ℝ) = fderiv ℝ (w.val e) z (η e z) ![v,p] +
      w.val e z ![fderiv ℝ (η e) z v,p] + w.val e z ![v,fderiv ℝ (η e) z p]) :
    ∃! u : FunR, (∀ e z, z ∈ e.val.target → η e z = I • hs.positive.chartGradient u e z) ∧
      ∀ x, hs.positive.momentOperator f a u x = 0 := by
  let A := fun e ↦ (-I) • η e
  have hrot (e) : I • A e = η e := by
    rw [show A e = (-I) • η e from rfl, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  have hA : IsSmoothChartField A := {
    smooth e z hz := contDiffAt_const.smul (hη.smooth e z hz)
    change e q z hz hx := by
      dsimp only [A, Pi.smul_apply]
      rw [map_smul, hη.change e q z hz hx] }
  have hholA (e z) (hz : z ∈ e.val.target) : ContDiffAt ℂ ω (A e) z :=
    (hhol e z hz).const_smul (-I)
  obtain ⟨D, hD⟩ := hs.positive.exists_drift_divergence f hA hholA
  let u := (-(2 * a)⁻¹) • D
  have ha := (mul_pos zero_lt_two hs.scale_pos).ne'
  have hu (x : X) : 2 * a * u x = -D x := by
    change 2 * a * (-(2 * a)⁻¹ * D x) = _
    rw [neg_mul, mul_neg, mul_inv_cancel_left₀ ha]
  have hg (e z) (hz : z ∈ e.val.target) : A e z = hs.positive.chartGradient u e z := by
    refine hs.positive.gradient_of_drift_divergence hs.equation hs.scale_pos.ne' u e (A e)
      (hholA e) ?_ ?_ ?_ hz
    · intro y hy
      rw [← Pi.smul_apply, hrot]
      exact hi e y hy
    · intro y hy
      rw [← Pi.smul_apply, hrot]
      exact hk e y hy
    · intro y hy
      rw [hu, hD e y hy, neg_sub]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro e z hz
    rw [← hg e z hz, ← Pi.smul_apply, hrot]
  · intro x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have h := hs.positive.drift_divergence_of_gradient f u a e (A e) (hg e) hz
      ((hholA e _ hz).differentiableAt (by simp))
    rw [← hD e _ hz, hu, add_neg_cancel, e.val.left_inv hx] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  · rintro v ⟨hv, hm⟩
    ext x
    let e := achart V x
    have hx : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx
    have hv' (y) (hy : y ∈ e.val.target) : A e y = hs.positive.chartGradient v e y := by
      dsimp only [A, Pi.smul_apply]
      rw [hv e y hy, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    have h := hs.positive.drift_divergence_of_gradient f v a e (A e) hv' hz
      ((hholA e _ hz).differentiableAt (by simp))
    rw [← hD e _ hz, e.val.left_inv hx, hm, mul_zero] at h
    apply mul_left_cancel₀ ha
    rw [hu]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

end LeanGeometry.Kahler
