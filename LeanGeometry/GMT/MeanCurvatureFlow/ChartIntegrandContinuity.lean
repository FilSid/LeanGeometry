module

public import LeanGeometry.GMT.MeanCurvatureFlow.ChartCurvature

/-! # Continuity of the chart integrands in Gaussian transport -/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Set Filter Function Topology
open scoped ContDiff InnerProductSpace Matrix
open LeanGeometry.Huisken1990 LeanGeometry.Ilmanen1995

variable {n : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A material vector field's tangent divergence is continuous on a regular
immersed C² chart. -/
public theorem continuous_chartTangentDivergence (F Y : X → E) (e : Fin n → X)
    (hF : ContDiff ℝ 2 F) (hY : ContDiff ℝ 1 Y)
    (hReg : ∀ x, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    Continuous (chartTangentDivergence F e Y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let v (i : Fin n) (y : X) := fderiv ℝ F y (e i)
  have hv (i : Fin n) : ContDiffAt ℝ 1 (v i) x :=
    (hF.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  change ContinuousAt (fun y ↦ ∑ i, ⟪dualTangent (fun j ↦ v j y) i,
    fderiv ℝ Y y (e i)⟫_ℝ) x
  apply tendsto_finsetSum
  intro i _
  exact ((contDiffAt_dualTangent hv (hReg x) i).continuousAt).inner
    (((hY.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt)

omit [FiniteDimensional ℝ E] in
/-- The chart Gram area density is continuous for a C² immersion. -/
public theorem continuous_surfaceDensity (F : X → E) (e : Fin n → X)
    (hF : ContDiff ℝ 2 F) : Continuous (surfaceDensity F e) := by
  unfold surfaceDensity
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).inner
    ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const))

/-- Both the weighted transport and material first variation integrands are
continuous in a regular material chart. -/
public theorem continuous_chart_transport_and_variation
    (F V Z : X → E) (e : Fin n → X) (χ ψ dψ : X → ℝ)
    (hF : ContDiff ℝ 2 F) (hV : ContDiff ℝ 1 V) (hZ : ContDiff ℝ 1 Z)
    (hReg : ∀ x, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    (hχ : Continuous χ) (hψ : Continuous ψ) (hdψ : Continuous dψ) :
    Continuous (fun x ↦ χ x * ((dψ x + ψ x * chartTangentDivergence F e V x) *
      surfaceDensity F e x)) ∧
    Continuous (fun x ↦ χ x * (surfaceDensity F e x *
      (chartTangentDivergence F e Z x + ⟪chartMeanCurvatureVector F e x,Z x⟫_ℝ))) := by
  have hJ := continuous_surfaceDensity F e hF
  have hdivV := continuous_chartTangentDivergence F V e hF hV hReg
  have hdivZ := continuous_chartTangentDivergence F Z e hF hZ hReg
  have hH : Continuous (chartMeanCurvatureVector F e) :=
    continuous_iff_continuousAt.mpr fun x ↦
      continuousAt_chartMeanCurvatureVector hF.contDiffAt e (hReg x)
  exact ⟨hχ.mul ((hdψ.add (hψ.mul hdivV)).mul hJ),
    hχ.mul (hJ.mul (hdivZ.add (hH.inner hZ.continuous)))⟩

end LeanGeometry.GMT.MeanCurvatureFlow
