module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # Second derivative chain rule for real normed spaces -/

namespace LeanGeometry.Ilmanen1995

open Filter
open scoped ContDiff Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The second Fréchet derivative of a composition of two chart maps, in
possibly different real normed spaces. -/
public theorem fderiv₂_chart_comp {Y V : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Y → V} {φ : X → Y} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x)) (u v : X) :
    fderiv ℝ (fderiv ℝ (F ∘ φ)) x u v =
      fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
        fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) := by
  have hNearF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 F (φ y) :=
    hφ.continuousAt.tendsto.eventually (hF.eventually (by norm_num))
  have hNear : fderiv ℝ (F ∘ φ) =ᶠ[𝓝 x] fun y ↦
      (fderiv ℝ F (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hNearF, hφ.eventually (by norm_num)] with y hyF hyφ
    exact fderiv_comp y (hyF.differentiableAt (by norm_num)) (hyφ.differentiableAt (by norm_num))
  have hDφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDcomp := (hDF.hasFDerivAt.comp x (hφ.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hDφ.hasFDerivAt
  simp only [Function.comp_apply] at hDcomp
  rw [hNear.fderiv_eq (𝕜 := ℝ), hDcomp.fderiv]
  rfl

end LeanGeometry.Ilmanen1995
