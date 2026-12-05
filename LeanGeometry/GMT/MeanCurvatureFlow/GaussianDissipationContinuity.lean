module

public import LeanGeometry.GMT.MeanCurvatureFlow.ChartCurvature

/-! # Continuity of the moving normal projection in a regular material chart -/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix
open LeanGeometry.Huisken1990

variable {n : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal projection onto the moving orthogonal complement of a regular
chart frame varies continuously with the point and with the vector projected. -/
public theorem continuousAt_chart_normalProjection {F W : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin n → X) (hW : ContinuousAt W x)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (fun y ↦
      (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F y (e i))))ᗮ.starProjection (W y)) x := by
  let v (i : Fin n) (y : X) := fderiv ℝ F y (e i)
  let G (y : X) := Matrix.gram ℝ (fun i ↦ v i y)
  have hv (i : Fin n) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent hImm).det_pos.ne'
  have hGram : ContinuousAt G x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hv i).continuousAt.inner (hv j).continuousAt
  have hdetC : ContinuousAt (fun y ↦ (G y).det) x :=
    continuous_id.matrix_det.continuousAt.comp hGram
  have hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ v i y) :=
    (hdetC.eventually_ne hdet).mono fun _ hy ↦ Matrix.linearIndependent_of_det_gram_ne_zero hy
  have hcont : ContinuousAt (fun y ↦ W y -
      ∑ i, ⟪dualTangent (fun j ↦ v j y) i, W y⟫_ℝ • v i y) x := by
    apply hW.sub
    exact tendsto_finsetSum _ fun i _ ↦
      (((contDiffAt_dualTangent hv hImm i).continuousAt).inner hW).smul (hv i).continuousAt
  exact hcont.congr_of_eventuallyEq (hframe.mono fun y hy ↦
    normalProjection_eq_sub_dual_sum hy _)

end LeanGeometry.GMT.MeanCurvatureFlow
