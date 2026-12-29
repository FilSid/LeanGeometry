module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardPotential
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardRotation

/-! # Parallel primitives in both coordinate systems

A parallel field in the fixed space of a Hessian is the gradient of
its derivative of the potential. Compute that gradient simultaneously
in complex and real coordinates, including its covariant derivative.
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

/-- Express a parallel field as a gradient in each chart together with
the value of the primitive and the vanishing of its covariant Hessian. -/
theorem IsPositiveForm.exists_parallel_primitive (hw : IsPositiveForm w)
    (p : FunR) (W : X → E) (hW : ∀ x, IsParallelAt w W x)
    (hH : ∀ (e : Chart n X) x, x ∈ e.val.source →
      let y := T (e.val x)
      chartRealCovDeriv w e (hw.chartRealGradient p e) y (chartRealField W e y) =
        chartRealField W e y) :
    ∃ s : FunR, (∀ (e : Chart n X) x, x ∈ e.val.source →
      let y := T (e.val x)
      s x = chartRealMetric w e y (hw.chartRealGradient p e y) (chartRealField W e y) ∧
        hw.chartRealGradient s e y = chartRealField W e y) ∧
      ∀ (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
        chartRealCovDeriv w e (hw.chartRealGradient s e) y v = 0 := by
  have hh (e : Chart n X) (y : E) (hy : S y ∈ e.val.target) :
      chartRealCovDeriv w e (hw.chartRealGradient p e) y (chartRealField W e y) =
        chartRealField W e y := by
    have h := hH e _ (e.val.map_target hy)
    dsimp only at h
    rwa [e.val.right_inv hy, ContinuousLinearEquiv.apply_symm_apply] at h
  obtain ⟨s,hs⟩ := hw.exists_potential_of_parallel p W hW hh
  refine ⟨s, ?_, ?_⟩
  · intro e x hx
    have hy : S (T (e.val x)) ∈ e.val.target := by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact e.val.map_source hx
    have h := hs e _ hy
    rwa [ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv hx] at h
  intro e y hy v
  have he : hw.chartRealGradient s e =ᶠ[𝓝 y] chartRealField W e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact (hs e z hz).2
  have h := (hW _ e (e.val.map_target hy)).2 v
  rw [e.val.right_inv hy, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [chartRealCovDeriv_apply, he.eq_of_nhds, he.fderiv_eq]
  exact h

/-- The intrinsic gradient pairing can be computed in a chart at the
point, without an inverse chart in the point argument. -/
theorem IsPositiveForm.gradientPair_eq_chartRealMetric (hw : IsPositiveForm w)
    (s r : FunR) (e : Chart n X) {x : X} (hx : x ∈ e.val.source) :
    let y := T (e.val x)
    hw.gradientPair s r x =
      chartRealMetric w e y (hw.chartRealGradient s e y) (hw.chartRealGradient r e y) := by
  have hy : S (T (e.val x)) ∈ e.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source hx
  have h := hw.gradientPair_eq_real_deriv s r e hy
  rwa [← hw.chartRealGradient_pairing s e hy, ContinuousLinearEquiv.symm_apply_apply,
    e.val.left_inv hx] at h

end LeanGeometry.Kahler
