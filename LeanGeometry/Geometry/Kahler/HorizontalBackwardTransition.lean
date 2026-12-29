module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Changing chart coordinates of tangent vectors

The real differential of a transition in Euclidean coordinates is the
same complex-linear map as the holomorphic transition Jacobian. These
maps compose on triple overlaps and preserve the metric pairing.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The real transition differential at a point in the source overlap. -/
@[expose] noncomputable def chartRealTransition (e q : Chart n X) (x : X) : E →L[ℝ] E :=
  fderiv ℝ ((T) ∘ (q.val ∘ e.val.symm) ∘ S) (T (e.val x))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

private theorem diff_change (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) :
    DifferentiableAt ℂ (q.val ∘ e.val.symm) (e.val x) :=
  (chart_change_contDiffAt e q (e.val.map_source he) (by rwa [e.val.left_inv he])).differentiableAt
    (by simp)

/-- In complex coordinates this is the holomorphic Jacobian. -/
theorem chartRealTransition_apply (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    S (chartRealTransition e q x v) = fderiv ℂ (q.val ∘ e.val.symm) (e.val x) (S v) := by
  rw [chartRealTransition, ContinuousLinearEquiv.comp_fderiv,
    ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, (diff_change e q he hq).fderiv_restrictScalars ℝ]
  rfl

/-- Changing to the same chart leaves the coordinate vector unchanged. -/
theorem chartRealTransition_self (e : Chart n X) {x : X} (he : x ∈ e.val.source) (v : E) :
    chartRealTransition e e x v = v := by
  have h : e.val ∘ e.val.symm =ᶠ[𝓝 (e.val x)] id :=
    (e.val.open_target.eventually_mem (e.val.map_source he)).mono fun _ h ↦ e.val.right_inv h
  apply (S).injective
  rw [chartRealTransition_apply e e he he, h.fderiv_eq, fderiv_id]
  rfl

/-- The real transition differentials satisfy the cocycle identity. -/
theorem chartRealTransition_comp (e q r : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (hr : x ∈ r.val.source) (v : E) :
    chartRealTransition q r x (chartRealTransition e q x v) = chartRealTransition e r x v := by
  have hx : e.val.symm (e.val x) ∈ q.val.source := by rwa [e.val.left_inv he]
  have h : r.val ∘ e.val.symm =ᶠ[𝓝 (e.val x)] (r.val ∘ q.val.symm) ∘ (q.val ∘ e.val.symm) := by
    filter_upwards [(e.val.continuousAt_symm (e.val.map_source he)).eventually
      (q.val.open_source.eventually_mem hx)] with y hy
    exact congrArg r.val (q.val.left_inv hy).symm
  have hd : DifferentiableAt ℂ (r.val ∘ q.val.symm) ((q.val ∘ e.val.symm) (e.val x)) := by
    rw [Function.comp_apply, e.val.left_inv he]
    exact diff_change q r hq hr
  apply (S).injective
  rw [chartRealTransition_apply q r hq hr, chartRealTransition_apply e q he hq,
    chartRealTransition_apply e r he hr, h.fderiv_eq, fderiv_comp _ hd (diff_change e q he hq),
    Function.comp_apply, e.val.left_inv he]
  rfl

/-- The differential preserves the complex structure. -/
theorem chartRealTransition_rotate (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    chartRealTransition e q x (Complex.I • v) = Complex.I • chartRealTransition e q x v := by
  apply (S).injective
  have hi (u : E) : S (Complex.I • u) = Complex.I • S u := rfl
  rw [chartRealTransition_apply e q he hq, hi, hi, chartRealTransition_apply e q he hq, map_smul]

/-- Changing coordinate vectors preserves the metric pairing. -/
theorem chartRealMetric_transition (w : ↥(closedForms n X)) (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (u v : E) :
    chartRealMetric w q (T (q.val x)) (chartRealTransition e q x u) (chartRealTransition e q x v) =
      chartRealMetric w e (T (e.val x)) u v := by
  have hx : e.val.symm (e.val x) ∈ q.val.source := by rwa [e.val.left_inv he]
  have h := w.property.2.2 e q _ (e.val.map_source he) hx (S u) (Complex.I • S v)
  rw [e.val.left_inv he, map_smul] at h
  simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
    chartRealTransition_apply e q he hq]
  exact h.symm

end LeanGeometry.Kahler
