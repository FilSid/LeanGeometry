module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardField
public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Abel

/-! # A primitive of a parallel field from the radial potential

For a parallel field W fixed by the covariant Hessian of p, the function
dp(W) has gradient W. In particular this construction is global without
choosing a primitive of a closed one-form by path integration.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private noncomputable def direction (p : FunR) (W : X → E) (x : X) : ℝ :=
  let e := achart V x
  fderiv ℝ (p ∘ e.val.symm) (e.val x) (S (W x))

private theorem direction_apply (p : FunR) (W : X → E) (q : Chart n X)
    {z : V} (hz : z ∈ q.val.target) :
    direction p W (q.val.symm z) =
      fderiv ℝ (p ∘ q.val.symm) z (S (chartRealField W q (T z))) := by
  let x := q.val.symm z
  let e := achart V x
  have he : x ∈ e.val.source := mem_chart_source _ _
  have hx : x ∈ q.val.source := q.val.map_target hz
  have h : p ∘ e.val.symm =ᶠ[𝓝 (e.val x)] (p ∘ q.val.symm) ∘ (q.val ∘ e.val.symm) := by
    have hq : e.val.symm (e.val x) ∈ q.val.source := by rwa [e.val.left_inv he]
    filter_upwards [(e.val.continuousAt_symm (e.val.map_source he)).eventually
      (q.val.open_source.eventually_mem hq)] with y hy
    exact congrArg p (q.val.left_inv hy).symm
  have hd := (chart_change_contDiffAt e q (e.val.map_source he)
    (by rwa [e.val.left_inv he])).differentiableAt (by simp)
  have hq : DifferentiableAt ℝ (p ∘ q.val.symm) ((q.val ∘ e.val.symm) (e.val x)) := by
    rw [Function.comp_apply, e.val.left_inv he, show q.val x = z from q.val.right_inv hz]
    exact (smooth_in_chart p q hz).differentiableAt (by simp)
  change fderiv ℝ (p ∘ e.val.symm) (e.val x) (S (W x)) = _
  rw [h.fderiv_eq, fderiv_comp _ hq (hd.restrictScalars ℝ), hd.fderiv_restrictScalars ℝ,
    Function.comp_apply, e.val.left_inv he, show q.val x = z from q.val.right_inv hz]
  simp only [chartRealField, ContinuousLinearEquiv.symm_apply_apply]
  erw [chartRealTransition_apply e q he hx]
  rfl

private theorem direction_euclidean (p : FunR) (W : X → E) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) :
    direction p W (e.val.symm (S y)) = fderiv ℝ (p ∘ e.val.symm ∘ S) y (chartRealField W e y) := by
  change _ = fderiv ℝ ((p ∘ e.val.symm) ∘ S) y (chartRealField W e y)
  rw [direction_apply p W e hy, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- A parallel field fixed by the Hessian of p is the gradient of dp(W). -/
theorem IsPositiveForm.exists_potential_of_parallel (hw : IsPositiveForm w) (p : FunR) (W : X → E)
    (hW : ∀ x, IsParallelAt w W x)
    (hH : ∀ (e : Chart n X) y, S y ∈ e.val.target →
      chartRealCovDeriv w e (hw.chartRealGradient p e) y (chartRealField W e y) =
        chartRealField W e y) :
    ∃ s : FunR, ∀ (e : Chart n X) y, S y ∈ e.val.target →
      s (e.val.symm (S y)) = chartRealMetric w e y (hw.chartRealGradient p e y)
        (chartRealField W e y) ∧ hw.chartRealGradient s e y = chartRealField W e y := by
  have hs : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (direction p W) := by
    intro x
    rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ,
      contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    let e := achart V x
    have he : x ∈ e.val.source := mem_chart_source _ _
    have hz := e.val.map_source he
    have hd := (smooth_in_chart p e hz).fderiv_right (m := ∞) (by simp)
    have hv := (S).contDiff.contDiffAt.comp _ (((hW x e he).1).comp _ (T).contDiff.contDiffAt)
    apply (hd.clm_apply hv).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with z h
    exact direction_apply p W e h
  let s : FunR := ⟨direction p W, hs⟩
  refine ⟨s, fun e y hy ↦ ⟨?_,?_⟩⟩
  · rw [hw.chartRealGradient_pairing p e hy]
    exact direction_euclidean p W e hy
  let g := p ∘ e.val.symm ∘ S
  have hg : ContDiffAt ℝ ∞ g y := (smooth_in_chart p e hy).comp y (S).contDiff.contDiffAt
  have hd := (hg.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hv := hW _ e (e.val.map_target hy)
  rw [e.val.right_inv hy, ContinuousLinearEquiv.apply_symm_apply] at hv
  have he : s ∘ e.val.symm ∘ S =ᶠ[𝓝 y] fun z ↦ fderiv ℝ g z (chartRealField W e z) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact direction_euclidean p W e hz
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hh := hw.chartRealCovDeriv_gradient p e hy u (chartRealField W e y)
  dsimp only at hh
  rw [hw.chartRealCovDeriv_gradient_symm p e hy, hH e y hy, chartRealMetric_symm w e hy] at hh
  have hu := hv.2 u
  rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hy] at hu
  rw [hw.chartRealGradient_pairing s e hy, he.fderiv_eq,
    fderiv_clm_apply hd (hv.1.differentiableAt (by simp)), _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    eq_neg_of_add_eq_zero_left hu, map_neg, hh]
  unfold g
  abel

end LeanGeometry.Kahler
