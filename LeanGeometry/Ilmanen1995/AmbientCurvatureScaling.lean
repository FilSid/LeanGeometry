module

public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import LeanGeometry.Ilmanen1995.MaterialTranslation
public import LeanGeometry.Ilmanen1995.CountableAreaScaling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Ambient homothety of the chart curvature fields -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology Pointwise

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem chart_tangentSpan_smul (v : Fin 2 → E) {c : ℝ} (hc : c ≠ 0) :
    Submodule.span ℝ (Set.range (fun i ↦ c • v i)) = Submodule.span ℝ (Set.range v) := by
  rw [show Set.range (fun i ↦ c • v i) = c • Set.range v by
    ext x
    change (∃ i, c • v i = x) ↔ x ∈ c • Set.range v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨v i, mem_range_self i, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩]
  exact Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr hc)

omit [FiniteDimensional ℝ E] in
private theorem gram_inv_smul_frame (v : Fin 2 → E) (hv : LinearIndependent ℝ v)
    {c : ℝ} (hc : c ≠ 0) :
    (Matrix.gram ℝ (fun i ↦ c • v i))⁻¹ = (c ^ 2)⁻¹ • (Matrix.gram ℝ v)⁻¹ := by
  rw [show Matrix.gram ℝ (fun i ↦ c • v i) = c ^ 2 • Matrix.gram ℝ v by
    ext i j
    simp only [Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right, Matrix.smul_apply,
      smul_eq_mul]
    ring]
  let k := Units.mk0 (c ^ 2) (pow_ne_zero _ hc)
  exact Matrix.inv_smul' (Matrix.gram ℝ v) k
    (isUnit_iff_ne_zero.mpr (Matrix.posDef_gram_of_linearIndependent hv).det_pos.ne')

private theorem normal_hessian_ambient_smul (F : X → E) (e : Fin 2 → X) (x u w : X)
    {c : ℝ} (hc : c ≠ 0) :
    chartNormalHessian (c • F) x e u w = c • chartNormalHessian F x e u w := by
  have hD₂ : fderiv ℝ (fderiv ℝ (c • F)) = c • fderiv ℝ (fderiv ℝ F) := by
    rw [fderiv_const_smul_field c]
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c
  have hv : (fun i ↦ fderiv ℝ (c • F) x (e i)) = fun i ↦ c • fderiv ℝ F x (e i) := by
    simp only [fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  have hProj := congrArg (fun L : Submodule ℝ E ↦ Lᗮ.starProjection)
    (chart_tangentSpan_smul (fun i ↦ fderiv ℝ F x (e i)) hc)
  simp only [chartNormalHessian, hD₂, hv, Pi.smul_apply, _root_.smul_apply, hProj, map_smul]

/-- The mean curvature vector in a regular material chart has inverse length
scaling under ambient dilation. -/
public theorem chartMeanCurvatureVector_ambient_smul (F : X → E) (e : Fin 2 → X) (x : X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) {c : ℝ} (hc : c ≠ 0) :
    chartMeanCurvatureVector (c • F) e x = c⁻¹ • chartMeanCurvatureVector F e x := by
  have hD₂ : fderiv ℝ (fderiv ℝ (c • F)) = c • fderiv ℝ (fderiv ℝ F) := by
    rw [fderiv_const_smul_field c]
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ F) c
  have hv : (fun i ↦ fderiv ℝ (c • F) x (e i)) = fun i ↦ c • fderiv ℝ F x (e i) := by
    simp only [fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  have hProj := congrArg (fun L : Submodule ℝ E ↦ Lᗮ.starProjection)
    (chart_tangentSpan_smul (fun i ↦ fderiv ℝ F x (e i)) hc)
  simp only [chartMeanCurvatureVector, hv, hD₂, Pi.smul_apply, _root_.smul_apply, hProj,
    gram_inv_smul_frame _ hImm hc, Matrix.smul_apply, smul_eq_mul, smul_smul]
  conv_rhs => rw [← map_smul]
  congr 1
  have hScalar (q : ℝ) : ((c ^ 2)⁻¹ * q) * c = c⁻¹ * q := by
    field_simp
  simp only [Finset.smul_sum, smul_smul, hScalar]

/-- The material squared second fundamental form has inverse squared length
scaling in any regular material basis. -/
public theorem chartSecondFundamentalSq_ambient_smul (F : X → E) (e : Fin 2 → X) (x : X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) {c : ℝ} (hc : c ≠ 0) :
    chartSecondFundamentalSq (c • F) e x = (c⁻¹) ^ 2 * chartSecondFundamentalSq F e x := by
  simp only [chartSecondFundamentalSq, normal_hessian_ambient_smul _ _ _ _ _ hc,
    fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  rw [gram_inv_smul_frame _ hImm hc]
  simp only [Matrix.smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  field_simp

/-- Two chart representatives agreeing near a point have the same
inverse-Gram mean curvature vector at that point. -/
public theorem chartMeanCurvatureVector_congr_of_eventuallyEq {F G : X → E}
    {x : X} (h : F =ᶠ[𝓝 x] G) (e : Fin 2 → X) :
    chartMeanCurvatureVector F e x = chartMeanCurvatureVector G e x := by
  simp only [chartMeanCurvatureVector, h.fderiv_eq, h.fderiv.fderiv_eq]

/-- Two chart representatives agreeing near a point have the same squared
norm of the second fundamental form at that point. -/
public theorem chartSecondFundamentalSq_congr_of_eventuallyEq {F G : X → E}
    {x : X} (h : F =ᶠ[𝓝 x] G) (e : Fin 2 → X) :
    chartSecondFundamentalSq F e x = chartSecondFundamentalSq G e x := by
  simp only [chartSecondFundamentalSq, chartNormalHessian, h.fderiv_eq, h.fderiv.fderiv_eq]

omit [FiniteDimensional ℝ E] in
/-- Equal immersion representatives on an open chart have the same extended
Gram density on that chart. -/
public theorem coareaAreaDensity_congr_of_eqOn_open {F G : ℝ × ℝ → E}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h : EqOn F G U) :
    coareaAreaDensity F U = coareaAreaDensity G U := by
  funext z
  by_cases hz : z ∈ U
  · have he : F =ᶠ[𝓝 z] G := (hU.eventually_mem hz).mono (fun _ hw ↦ h hw)
    simp only [coareaAreaDensity, indicator_of_mem hz, Huisken1990.surfaceDensity, he.fderiv_eq]
  · simp only [coareaAreaDensity, indicator_of_notMem hz]

end LeanGeometry.Ilmanen1995
