module

public import LeanGeometry.Bridges.Kahler.ShrinkerMoment
public import Mathlib.Analysis.Complex.Circle
import LeanGeometry.Bridges.Kahler.ShrinkerKillingClosureVariation
import LeanGeometry.Geometry.Kahler.Hamilton
import LeanGeometry.Geometry.Kahler.GradientCartan
import LeanGeometry.Geometry.Kahler.VolumeVariation
import LeanGeometry.Geometry.Kahler.HolomorphicFlowGenerator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # The potential of the soliton density in reduction charts

Sun–Zhang (3.9), (3.13)–(3.15). In a chart of the original atlas the
negative logarithm of the weighted density has complex Hessian aω.
Its two derivatives along the complexified circle orbit include the
Jacobian terms of the generator. Keeping these terms allows a further
holomorphic change of coordinates before taking the quotient.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The local potential f − log det g in a chart of the original atlas. -/
@[expose] noncomputable def reductionPotential (w : ↥(closedForms n X)) (f : FunR)
    (e : Chart n X) : V → ℝ :=
  f ∘ e.val.symm - fun z ↦ Real.log (metricMatrix w e z).det.re

omit [IsManifold 𝓘(ℂ, V) ω X] in
private theorem log_det_smooth (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ Real.log (metricMatrix w e y).det.re) z :=
  (Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)).log
    (hw.det_pos e hz).ne'

theorem IsPositiveForm.reductionPotential_smooth (hw : IsPositiveForm w) (f : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (reductionPotential w f e) z :=
  (smooth_in_chart f e hz).sub (log_det_smooth hw e hz)

/-- The soliton equation determines the local complex Hessian. -/
theorem IsKahlerRicciShrinker.localDDC_reductionPotential [T3Space X]
    (hs : IsKahlerRicciShrinker w f a)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    localDDC (reductionPotential w f e) z = a • w.val e z := by
  have h := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z) hs.equation
  change hs.positive.ricci.val e z + (ddC n X f).val e z = a • w.val e z at h
  rw [hs.positive.ricci_apply e hz, ddC_apply f e hz] at h
  rw [reductionPotential, localDDC_sub ((smooth_in_chart f e hz).of_le (by simp))
    ((log_det_smooth hs.positive e hz).of_le (by simp)), sub_eq_add_neg]
  exact (add_comm _ _).trans h

namespace IsPositiveForm

/-- In an arbitrary chart the two orbit derivatives contain the real
divergences of η and Jη with respect to coordinate volume. -/
theorem fderiv_reductionPotential (hw : IsPositiveForm w) (f u : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hη : DifferentiableAt ℂ (I • hw.chartGradient u e) z)
    (hi : fderiv ℝ (f ∘ e.val.symm) z (I • hw.chartGradient u e z) = 0)
    (hm : hw.momentOperator f a u (e.val.symm z) = 0) :
    let η := I • hw.chartGradient u e
    let D := LinearMap.toMatrix' (fderiv ℂ η z).toLinearMap
    fderiv ℝ (reductionPotential w f e) z (η z) = 2 * D.trace.re ∧
    fderiv ℝ (reductionPotential w f e) z (I • η z) =
      2 * (I • D).trace.re - 2 * a * u (e.val.symm z) := by
  intro η D
  have hA : DifferentiableAt ℂ (hw.chartGradient u e) z := by
    simpa only [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] using hη.const_smul (-I)
  have hD : D = I • LinearMap.toMatrix' (fderiv ℂ (hw.chartGradient u e) z).toLinearMap := by
    unfold D η
    rw [(hA.hasFDerivAt.const_smul I).fderiv]
    rfl
  have hF (v : V) : fderiv ℝ (reductionPotential w f e) z v =
      fderiv ℝ (f ∘ e.val.symm) z v -
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w e y).det.re) z v := by
    rw [reductionPotential, fderiv_sub ((smooth_in_chart f e hz).differentiableAt (by simp))
      ((log_det_smooth hw e hz).differentiableAt (by simp))]
    rfl
  constructor
  · dsimp only [η, Pi.smul_apply]
    rw [hF, hD, trace_smul, smul_eq_mul, I_mul_re, mul_neg, hi,
      hw.rotated_divergence u e hz hA, zero_sub]
  · have hd := hw.log_det_variation e hz hA ((2 : ℝ) • ddC n X u) (hw.gradient_cartan u e hz)
    rw [metricMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at hd
    rw [hw.momentOperator_apply f a u e hz, smul_smul, I_mul_I, neg_one_smul, map_neg] at hm
    dsimp only [η, Pi.smul_apply]
    rw [hF, hD, smul_smul, smul_smul, I_mul_I, neg_one_smul, neg_one_smul, map_neg,
      map_neg, trace_neg, neg_re]
    linarith only [hd, hm]

/-- The generator of a holomorphic Hamiltonian circle action is holomorphic
in the chart. Potential invariance and the normalized moment equation give
both derivatives of the local density potential. -/
theorem fderiv_reductionPotential_circle [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (f u : FunR)
    (hhol : ∀ g : Circle, ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω (fun x : X ↦ g • x))
    (hf : ∀ (g : Circle) (x : X), f (g • x) = f x)
    (hgen : ∀ (x : X) (q : Chart n X), x ∈ q.val.source →
      HasDerivAt (fun t ↦ q.val (Circle.exp t • x)) (I • hw.chartGradient u q (q.val x)) 0)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hm : hw.momentOperator f a u (e.val.symm z) = 0) :
    let η := I • hw.chartGradient u e
    let D := LinearMap.toMatrix' (fderiv ℂ η z).toLinearMap
    ContDiffAt ℂ ω η z ∧
    fderiv ℝ (reductionPotential w f e) z (η z) = 2 * D.trace.re ∧
    fderiv ℝ (reductionPotential w f e) z (I • η z) =
      2 * (I • D).trace.re - 2 * a * u (e.val.symm z) := by
  let Φ : Flow ℝ X := {
    toFun t x := Circle.exp t • x
    cont' := (Circle.exp.continuous.comp continuous_fst).smul continuous_snd
    map_add' s t x := by rw [Circle.exp_add, mul_smul]
    map_zero' x := by rw [Circle.exp_zero, one_smul] }
  obtain ⟨Y, -, hy, hv⟩ := exists_holomorphic_flow_generator Φ (fun t ↦ hhol (Circle.exp t))
  have he : I • hw.chartGradient u e =ᶠ[𝓝 z] Y e := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy'
    have ht := hv (e.val.symm y) 0 e (by rw [Φ.map_zero_apply]; exact e.val.map_target hy')
    have hg := hgen (e.val.symm y) e (e.val.map_target hy')
    rw [e.val.right_inv hy'] at hg
    rw [Φ.map_zero_apply, e.val.right_inv hy'] at ht
    exact hg.unique ht
  have ha := (hy e z hz).congr_of_eventuallyEq he
  have hi := fderiv_eq_zero_of_invariant_flow f Φ (fun t ↦ hf (Circle.exp t)) Y hv e z hz
  rw [← he.eq_of_nhds] at hi
  exact ⟨ha, hw.fderiv_reductionPotential f u e hz (ha.differentiableAt (by simp)) hi hm⟩

end IsPositiveForm

end LeanGeometry.Kahler
