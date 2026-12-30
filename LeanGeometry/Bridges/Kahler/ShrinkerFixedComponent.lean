module

public import LeanGeometry.Geometry.Kahler.ConeGradient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.MulAction
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import LeanGeometry.Geometry.Kahler.GradientContinuation
import LeanGeometry.Topology.FixedComponentMinimum
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! # Fixed components of a holomorphic Hamiltonian circle action

In the orbit argument of Sun–Zhang, Proposition 3.10, the Hamiltonian
is the potential of the perturbed circle generator. Holomorphicity
transports the ordinary gradient because the action transports its
rotation. This gives an invariant short gradient trajectory through
each point fixed by any one element of the circle.
-/

public section

namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Set Filter Metric Complex
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
local notation "V" => (Fin n → ℂ)

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hhol : ∀ a : Circle, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (fun y : X ↦ a • y))
    (hgen : ∀ (y : X) (e : Chart n X), y ∈ e.val.source →
      HasDerivAt (fun t ↦ e.val (Circle.exp t • y)) (I • hw.chartGradient f e (e.val y)) 0)

include hhol hgen

/-- A holomorphic Hamiltonian circle transports the gradient of its Hamiltonian. -/
theorem gradient_smul (a : Circle) (y : X) (e q : Chart n X)
    (he : y ∈ e.val.source) (hq : a • y ∈ q.val.source) :
    fderiv ℂ (q.val ∘ (fun z : X ↦ a • z) ∘ e.val.symm) (e.val y)
      (hw.chartGradient f e (e.val y)) = hw.chartGradient f q (q.val (a • y)) := by
  let F := q.val ∘ (fun z : X ↦ a • z) ∘ e.val.symm
  have hF : DifferentiableAt ℂ F (e.val y) :=
    (contDiffAt_comp_charts (hhol a) e q (e.val.map_source he)
      (by simpa only [e.val.left_inv he] using hq)).differentiableAt (by simp)
  have hF' : DifferentiableAt ℂ F (e.val (Circle.exp 0 • y)) := by
    simpa only [Circle.exp_zero, one_smul] using hF
  have hd := (hF'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (hgen y e he)
  simp only [Circle.exp_zero, one_smul] at hd
  change HasDerivAt _ (fderiv ℂ F (e.val y) (I • hw.chartGradient f e (e.val y))) 0 at hd
  rw [map_smul] at hd
  apply smul_right_injective _ I_ne_zero
  apply hd.unique
  apply (hgen (a • y) q hq).congr_of_eventuallyEq
  have hc : Continuous (fun t ↦ Circle.exp t • y) := Circle.exp.continuous.smul continuous_const
  filter_upwards [hc.continuousAt.eventually
    (e.val.open_source.eventually_mem (by simpa using he : Circle.exp 0 • y ∈ e.val.source))]
      with t ht
  change q.val (a • e.val.symm (e.val (Circle.exp t • y))) = q.val (Circle.exp t • a • y)
  rw [e.val.left_inv ht, ← mul_smul, mul_comm, mul_smul]

private theorem gradient_curve_smul (a : Circle) {γ : ℝ → X} {U : Set ℝ}
    (hγ : hw.IsGradientCurveOn f γ U) :
    hw.IsGradientCurveOn f (fun t ↦ a • γ t) U := by
  intro t ht
  obtain ⟨hc, hv⟩ := hγ t ht
  refine ⟨continuousAt_const.smul hc, fun q hq ↦ ?_⟩
  let e := achart V (γ t)
  have he : γ t ∈ e.val.source := mem_chart_source _ _
  have hF := (contDiffAt_comp_charts (hhol a) e q (e.val.map_source he)
    (by simpa only [e.val.left_inv he] using hq)).differentiableAt (by simp)
  have hd := (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hv e he)
  change HasDerivAt _ (fderiv ℂ (q.val ∘ (fun z : X ↦ a • z) ∘ e.val.symm) (e.val (γ t))
    (hw.chartGradient f e (e.val (γ t)))) t at hd
  rw [hw.gradient_smul f hhol hgen a _ e q he hq] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem he)] with s hs
  simp only [Function.comp_apply, e.val.left_inv hs]

private theorem smul_eq_of_gradientSq_eq_zero (y : X) (hy : hw.gradientSq f y = 0)
    (a : Circle) : a • y = y := by
  let e := achart V y
  have he : y ∈ e.val.source := mem_chart_source _ _
  have hv : hw.chartGradient f e (e.val y) = 0 := by
    by_contra hn
    exact (hw e _ (e.val.map_source he) _ hn).ne' hy
  let γ := fun t ↦ Circle.exp t • y
  have hc : Continuous γ := Circle.exp.continuous.smul continuous_const
  have hd (q : Chart n X) (s : ℝ) (hs : γ s ∈ q.val.source) :
      HasDerivAt (q.val ∘ γ) 0 s := by
    have h := hw.gradient_smul f hhol hgen (Circle.exp s) y e q he hs
    rw [hv, map_zero] at h
    have hd := hgen (γ s) q hs
    rw [show hw.chartGradient f q (q.val (γ s)) = 0 from h.symm, smul_zero] at hd
    have ht := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact hd :
      HasDerivAt (fun t ↦ q.val (Circle.exp t • γ s)) 0 (s - s))
    apply ht.congr_of_eventuallyEq
    exact Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply, γ, ← mul_smul, ← Circle.exp_add, sub_add_cancel]
  have hl : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).mpr fun t ↦ ?_
    let q := achart V (γ t)
    have ht : γ t ∈ q.val.source := mem_chart_source _ _
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (q.val.open_source.mem_nhds ht))
    filter_upwards [ball_mem_nhds t hr] with s hs
    apply q.val.injOn (hsub hs) ht
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
      (fun u hu ↦ (hd q u (hsub hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd q u (hsub hu)).deriv) hs (mem_ball_self hr)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  simpa only [γ, Circle.exp_zero, one_smul] using hl.apply_eq_of_preconnectedSpace t 0

/-- For a holomorphic circle action generated by the rotated gradient of
an exhaustion, every stabilizer element fixes a component through the
given point containing a point fixed by the whole circle. The generator
equation is needed only at time zero. -/
theorem exists_fixedPoint_mem_connectedComponentIn_of_circle [T2Space X]
    (hc : ∀ c, IsCompact {z | f z ≤ c}) (g : Circle) (x : X) (hx : g • x = x) :
    ∃ z ∈ connectedComponentIn {w : X | g • w = w} x, ∀ a : Circle, a • z = z := by
  apply exists_fixedPoint_mem_connectedComponentIn_of_hasDerivAt f
    f.contMDiff.continuous hc g x hx
  intro y hy
  obtain ⟨r, hr, hnear⟩ := hw.exists_gradient_curve_near f y
  obtain ⟨γ, he, hγ⟩ := hnear.self_of_nhds 0
  have h₀ : (0 : ℝ) ∈ ball 0 r := mem_ball_self hr
  have hI := (convex_ball (0 : ℝ) r).isPreconnected
  refine ⟨ball 0 r, γ, hw.gradientSq f (γ 0), isOpen_ball, hI, h₀, he,
    fun t ht ↦ (hγ t ht).1.continuousWithinAt, ?_, ?_, ?_⟩
  · have h := hw.gradient_curve_smul f hhol hgen g hγ
    exact fun _ ht ↦ h.eqOn hγ isOpen_ball hI h₀ (by rw [he, hy]) ht
  · let e := achart V (γ 0)
    have hx₀ : γ 0 ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source hx₀
    have h := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 ((hγ 0 h₀).2 e hx₀)
    rw [← hw.chartGradient_pairing f e hz, ← hw.gradientSq_apply f e hz,
      e.val.left_inv hx₀] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [(hγ 0 h₀).1.eventually (e.val.open_source.eventually_mem hx₀)] with s hs
    exact congrArg f (e.val.left_inv hs).symm
  · rw [he]
    exact hw.smul_eq_of_gradientSq_eq_zero f hhol hgen y

end LeanGeometry.Kahler.IsPositiveForm
