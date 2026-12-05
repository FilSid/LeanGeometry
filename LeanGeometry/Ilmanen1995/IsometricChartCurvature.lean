module

public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Curvature in an isometrically included ambient space -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

variable {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- Postcomposing a chart with a linear isometry maps its differential by the same isometry. -/
public theorem fderiv_linearIsometry_comp (I : E →ₗᵢ[ℝ] E') {F : X → E} {x : X}
    (hF : DifferentiableAt ℝ F x) :
    fderiv ℝ (I ∘ F) x = I.toContinuousLinearMap.comp (fderiv ℝ F x) :=
  (I.toContinuousLinearMap.hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- A locally isometric inclusion preserves the induced Gram matrix. -/
public theorem chartGram_linearIsometry_of_eventuallyEq {ι : Type*} [Fintype ι]
    (I : E →ₗᵢ[ℝ] E') {F : X → E} {G : X → E'} {x : X}
    (hF : DifferentiableAt ℝ F x) (hEq : G =ᶠ[𝓝 x] I ∘ F) (e : ι → X) :
    Matrix.gram ℝ (fun i ↦ fderiv ℝ G x (e i)) =
      Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i)) := by
  ext i j
  rw [hEq.fderiv_eq, fderiv_linearIsometry_comp I hF]
  exact I.inner_map_map _ _

private theorem chartHessian_linearIsometry (I : E →ₗᵢ[ℝ] E') {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (u v : X) :
    fderiv ℝ (fderiv ℝ (I ∘ F)) x u v = I (fderiv ℝ (fderiv ℝ F) x u v) := by
  let L := ContinuousLinearMap.compL ℝ X E E' I.toContinuousLinearMap
  have hLoc : fderiv ℝ (I ∘ F) =ᶠ[𝓝 x] L ∘ fderiv ℝ F :=
    (hF.eventually (by norm_num)).mono fun _ hy ↦
      fderiv_linearIsometry_comp I (hy.differentiableAt (by norm_num))
  rw [hLoc.fderiv_eq]
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [(L.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

private theorem isometry_normalProjection_frame {ι : Type*} (I : E →ₗᵢ[ℝ] E')
    (b : ι → E) (v : E) :
    (Submodule.span ℝ (range (I ∘ b)))ᗮ.starProjection (I v) =
      I ((Submodule.span ℝ (range b))ᗮ.starProjection v) := by
  let P := Submodule.span ℝ (range b)
  have hSpan : Submodule.span ℝ (range (I ∘ b)) = P.map I.toLinearMap := by
    dsimp only [P]
    rw [Submodule.map_span]
    congr 1
    exact range_comp (⇑I) b
  rw [hSpan, Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
    map_sub, I.map_starProjection P v]

/-- Normal Hessians of isometrically included charts are the included normal Hessians. -/
public theorem chartNormalHessian_linearIsometry (I : E →ₗᵢ[ℝ] E') {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X) (u v : X) :
    chartNormalHessian (I ∘ F) x e u v = I (chartNormalHessian F x e u v) := by
  simp only [chartNormalHessian, chartHessian_linearIsometry I hF,
    fderiv_linearIsometry_comp I (hF.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply]
  exact isometry_normalProjection_frame I _ _

/-- The mean curvature vector of an isometrically included chart is the
image of the original mean curvature vector. -/
public theorem chartMeanCurvatureVector_linearIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : E →ₗᵢ[ℝ] E') {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : ι → X) :
    chartMeanCurvatureVector (I ∘ F) e x = I (chartMeanCurvatureVector F e x) := by
  have hD := hF.differentiableAt (by norm_num)
  have hGram : Matrix.gram ℝ (fun i ↦ fderiv ℝ (I ∘ F) x (e i)) =
      Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i)) :=
    chartGram_linearIsometry_of_eventuallyEq I hD (EventuallyEq.rfl) e
  simp only [chartMeanCurvatureVector]
  rw [hGram]
  simp only [chartHessian_linearIsometry I hF, fderiv_linearIsometry_comp I hD,
    ContinuousLinearMap.comp_apply]
  simp_rw [← map_smul I, ← map_sum I]
  exact isometry_normalProjection_frame I _ _

/-- The squared norm of the second fundamental form is unchanged
by any linear isometric inclusion of the ambient space. -/
public theorem chartSecondFundamentalSq_linearIsometry (I : E →ₗᵢ[ℝ] E') {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X) :
    chartSecondFundamentalSq (I ∘ F) e x = chartSecondFundamentalSq F e x := by
  have hGram := chartGram_linearIsometry_of_eventuallyEq I
    (hF.differentiableAt (by norm_num)) (EventuallyEq.rfl) e
  simp only [chartSecondFundamentalSq, hGram, chartNormalHessian_linearIsometry I hF,
    I.inner_map_map]

/-- Mean curvature transfers when the chart agrees near the point with the
isometrically included original chart. -/
public theorem chartMeanCurvatureVector_linearIsometry_of_eventuallyEq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : E →ₗᵢ[ℝ] E') {F : X → E} {G : X → E'} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hEq : G =ᶠ[𝓝 x] I ∘ F) (e : ι → X) :
    chartMeanCurvatureVector G e x = I (chartMeanCurvatureVector F e x) := by
  calc
    chartMeanCurvatureVector G e x = chartMeanCurvatureVector (I ∘ F) e x := by
      simp only [chartMeanCurvatureVector, hEq.fderiv_eq, hEq.fderiv.fderiv_eq]
    _ = _ := chartMeanCurvatureVector_linearIsometry I hF e

/-- The squared second fundamental form transfers when the chart agrees
near the point with the isometrically included original chart. -/
public theorem chartSecondFundamentalSq_linearIsometry_of_eventuallyEq (I : E →ₗᵢ[ℝ] E')
    {F : X → E} {G : X → E'} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hEq : G =ᶠ[𝓝 x] I ∘ F) (e : Fin 2 → X) :
    chartSecondFundamentalSq G e x = chartSecondFundamentalSq F e x := by
  calc
    chartSecondFundamentalSq G e x = chartSecondFundamentalSq (I ∘ F) e x := by
      simp only [chartSecondFundamentalSq, chartNormalHessian, hEq.fderiv_eq, hEq.fderiv.fderiv_eq]
    _ = _ := chartSecondFundamentalSq_linearIsometry I hF e

end LeanGeometry.Ilmanen1995
