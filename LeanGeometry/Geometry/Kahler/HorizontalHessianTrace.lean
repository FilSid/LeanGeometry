module

public import LeanGeometry.Geometry.Kahler.DriftBochner
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Geometry.Kahler.Pluriharmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The trace of the squared Hessian of a limit primitive

For the primitive p = G/a in Xu–Zhang §3, the centered function p − d/a
is a drift eigenfunction of rate 2a. Its energy is 2p. The weighted
Bochner identity then determines the squared Hessian trace.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Normalize the energy identity for the primitive at an arbitrary positive scale. -/
theorem IsPositiveForm.gradientSq_of_scaled_limit (hw : IsPositiveForm w)
    (G p : FunR) {a : ℝ} (ha : 0 < a) (hp : ∀ x, p x = G x / a)
    (hG : ∀ x, hw.gradientSq G x = 2 * a * G x) (x : X) :
    hw.gradientSq p x = 2 * p x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) (G x) :=
    (hasDerivAt_id' (G x)).div_const a
  have he : ⇑p =ᶠ[𝓝 x] (fun t : ℝ ↦ t / a) ∘ G := Eventually.of_forall hp
  rw [← hw.gradientPair_self, hw.gradientPair_comp_left G p p he hd,
    hw.gradientPair_comm G p, hw.gradientPair_comp_left G G p he hd,
    hw.gradientPair_self, hG, hp]
  field_simp

private theorem shifted_gradient (hw : IsPositiveForm w) (p q : FunR)
    {c : ℝ} (he : ∀ x, q x = p x - c) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    hw.chartGradient q e z = hw.chartGradient p e z := by
  have h : q ∘ e.val.symm = fun y ↦ (p ∘ e.val.symm) y - c := funext fun _ ↦ he _
  have hd : (globalDC n X q).val e z = (globalDC n X p).val e z := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [globalDC_apply q e hz, globalDC_apply p e hz, h, fderiv_sub_const]
  rw [IsPositiveForm.chartGradient, hd, IsPositiveForm.chartGradient]

private theorem shifted_laplacian (hw : IsPositiveForm w) (f p : FunR) (c : ℝ) (x : X) :
    hw.driftLaplacian f (p - ContMDiffMap.const c) x = hw.driftLaplacian f p x := by
  let q : FunR := p - ContMDiffMap.const c
  let e := achart V x
  have hz : e.val x ∈ e.val.target := e.val.map_source (mem_chart_source _ _)
  have hg : hw.gradientPair f q x = hw.gradientPair f p x := by
    dsimp only [IsPositiveForm.gradientPair]
    rw [shifted_gradient hw p q (c := c) (fun _ ↦ rfl) e hz]
  have hc : ddC n X (ContMDiffMap.const c) = 0 :=
    ddC_zero_of_locally_constant _ (fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hd : ddC n X q = ddC n X p := by
    unfold q
    rw [map_sub, hc]
    exact sub_zero (ddC n X p)
  change hw.driftLaplacian f q x = _
  dsimp only [IsPositiveForm.driftLaplacian]
  rw [hd, hg]

private theorem doubled_laplacian (hw : IsPositiveForm w) (f p : FunR) (x : X) :
    hw.driftLaplacian f ((2 : ℝ) • p) x = 2 * hw.driftLaplacian f p x := by
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (p x) := by
    simpa only [mul_one] using (hasDerivAt_id' (p x)).const_mul (2 : ℝ)
  have hg : hw.gradientPair f ((2 : ℝ) • p) x = 2 * hw.gradientPair f p x := by
    rw [hw.gradientPair_comm f, hw.gradientPair_comm f,
      hw.gradientPair_comp_left p f _ (EventuallyEq.refl _ _) hd]
  simp only [IsPositiveForm.driftLaplacian, map_smul, metricMatrix_smul, Matrix.mul_smul,
    trace_smul, Complex.smul_re, smul_eq_mul, hg]
  ring

/-- For the affine drift equation with energy 2p, the trace of the
square of the real Hessian equals the constant term of the real Laplacian. -/
theorem IsKahlerRicciShrinker.chartRealCovDeriv_gradient_trace_sq [T3Space X]
    {f : FunR} {a : ℝ} (hs : IsKahlerRicciShrinker w f a) (p : FunR)
    {d : ℝ} (hE : ∀ x, hs.positive.gradientSq p x = 2 * p x)
    (hL : ∀ x, hs.positive.driftLaplacian f p x = 2 * d - 2 * a * p x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let H := (chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y).toLinearMap
    LinearMap.trace ℝ E (H * H) = 2 * d := by
  let q : FunR := p - ContMDiffMap.const (d / a)
  let U : FunR := (2 : ℝ) • p
  have hq (x : X) : q x = p x - d / a := rfl
  have hU (x : X) : U x = hs.positive.gradientSq q x := by
    let r := achart V x
    have hz : r.val x ∈ r.val.target := r.val.map_source (mem_chart_source _ _)
    change 2 * p x = _
    rw [← hE, IsPositiveForm.gradientSq, IsPositiveForm.gradientSq,
      shifted_gradient hs.positive p q hq r hz]
  have hd (x : X) : hs.positive.driftLaplacian f q x = -(2 * a) * q x := by
    rw [hq, shifted_laplacian, hL]
    linarith only [div_mul_cancel₀ d hs.scale_pos.ne']
  have he : hs.positive.chartRealGradient q e =ᶠ[𝓝 y] hs.positive.chartRealGradient p e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact congrArg (euclideanModelEquiv n) (shifted_gradient hs.positive p q hq e hz)
  have hH : chartRealCovDeriv w e (hs.positive.chartRealGradient q e) y =
      chartRealCovDeriv w e (hs.positive.chartRealGradient p e) y := by
    unfold chartRealCovDeriv
    rw [he.fderiv_eq, he.eq_of_nhds]
  have h := hs.driftLaplacian_gradientSq_eq q U hU hd e hy
  dsimp only at h ⊢
  rw [hH, doubled_laplacian, hL, show U (e.val.symm (S y)) = 2 * p (e.val.symm (S y)) from rfl] at h
  linarith only [h]

end LeanGeometry.Kahler
