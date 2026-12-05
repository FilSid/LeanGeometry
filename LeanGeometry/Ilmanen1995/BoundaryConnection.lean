module

public import LeanGeometry.Ilmanen1995.BoundaryTurning
public import LeanGeometry.Ilmanen1995.ConnectionForm

/-! # The boundary integral of the chart connection form

The frame connection term along an arc is the pullback of the same
chart 1-form whose exterior derivative is minus the Gaussian curvature form.
-/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped InnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pulling the chart connection form back along a boundary parametrization
gives the connection coefficient of the frame along the curve. -/
public theorem chartConnectionForm_along_curve_eq {U V : X → E} {σ : ℝ → X} {t : ℝ}
    (hU : DifferentiableAt ℝ U (σ t)) (hσ : DifferentiableAt ℝ σ t) :
    chartConnectionForm U V (σ t) (fun _ ↦ deriv σ t) =
      ⟪deriv (U ∘ σ) t, V (σ t)⟫_ℝ := by
  rw [chartConnectionForm_apply, (hU.hasFDerivAt.comp_hasDerivAt t hσ.hasDerivAt).deriv]

/-- The boundary geodesic-curvature density integrates to the tangent angle
change and the line integral of the chart connection form. -/
public theorem integral_geodesicCurvature_eq_chartConnectionForm {F U V : X → E}
    {σ : ℝ → X} {θ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V) (hσ : ContDiff ℝ 1 σ)
    (hθ : ContDiff ℝ 1 θ) (hγ : ∀ t ∈ Icc a b, deriv (F ∘ σ) t ≠ 0)
    (hFrame : ∀ t ∈ Icc a b,
      ‖U (σ t)‖ = 1 ∧ ‖V (σ t)‖ = 1 ∧ ⟪U (σ t), V (σ t)⟫_ℝ = 0)
    (hT : ∀ t ∈ Icc a b, NormedSpace.normalize (deriv (F ∘ σ) t) =
      frameTangent (U (σ t)) (V (σ t)) (θ t)) :
    (∫ t in a..b, geodesicCurvature (F ∘ σ)
      (fun t ↦ frameConormal (U (σ t)) (V (σ t)) (θ t)) t * ‖deriv (F ∘ σ) t‖) =
    θ b - θ a + (∫ t in a..b, chartConnectionForm U V (σ t) (fun _ ↦ deriv σ t)) := by
  have hConn (t : ℝ) :
      chartConnectionForm U V (σ t) (fun _ ↦ deriv σ t) =
        ⟪deriv (U ∘ σ) t, V (σ t)⟫_ℝ :=
    chartConnectionForm_along_curve_eq (hU.differentiable (by norm_num) (σ t))
      (hσ.differentiable (by norm_num) t)
  simp_rw [hConn]
  exact integral_geodesicCurvature_eq hab (hU.comp hσ) (hV.comp hσ) hθ hγ hFrame hT

end LeanGeometry.Ilmanen1995
