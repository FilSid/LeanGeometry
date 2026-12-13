module

public import LeanGeometry.Ilmanen1995.AmbientCurvatureScaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # The vector shrinker equation under a spatial dilation -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped Pointwise

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ambient position relative to the center, projected to the orthogonal
complement of the immersed tangent plane. -/
@[expose] public noncomputable def chartNormalPosition
    (F : X → E) (e : Fin 2 → X) (y : E) (x : X) : E :=
  (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))ᗮ.starProjection (F x-y)

/-- The mean curvature vector plus the normal drift at remaining time
`τ`. At `τ = 1` this is Ilmanen's equation (5). -/
@[expose] public noncomputable def chartShrinkerResidual
    (τ : ℝ) (F : X → E) (e : Fin 2 → X) (y : E) (x : X) : E :=
  chartMeanCurvatureVector F e x + (2 * τ)⁻¹ • chartNormalPosition F e y x

/-- Ambient dilation does not change the tangent subspace and multiplies
the normal displacement from the dilated center by the same factor. -/
public theorem chartNormalPosition_ambient_smul (F : X → E) (e : Fin 2 → X)
    (y : E) (x : X) {a : ℝ} (ha : a ≠ 0) :
    chartNormalPosition (a • F) e (a • y) x = a • chartNormalPosition F e y x := by
  let v (i : Fin 2) := fderiv ℝ F x (e i)
  have hv : (fun i ↦ fderiv ℝ (a • F) x (e i)) = fun i ↦ a • v i := by
    funext i
    rw [fderiv_const_smul_field]
    rfl
  have hr : range (fun i ↦ a • v i) = a • range v := by
    ext z
    change (∃ i, a • v i = z) ↔ ∃ w ∈ range v, a • w = z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨v i,mem_range_self i,rfl⟩
    · rintro ⟨w,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  have hspan : Submodule.span ℝ (range fun i ↦ fderiv ℝ (a • F) x (e i)) =
      Submodule.span ℝ (range v) := by
    rw [hv,hr,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr ha)]
  have hProj := congrArg (fun L : Submodule ℝ E ↦ Lᗮ.starProjection) hspan
  rw [chartNormalPosition,chartNormalPosition,hProj]
  change (Submodule.span ℝ (range v))ᗮ.starProjection (a • F x - a • y) =
    a • (Submodule.span ℝ (range v))ᗮ.starProjection (F x-y)
  rw [← smul_sub,map_smul]

/-- Parabolic dilation transports the actual chart shrinker residual with
homogeneity minus one. -/
public theorem chartShrinkerResidual_dilate
    (τ : ℝ) (F : X → E) (e : Fin 2 → X) (y : E) (x : X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) {a : ℝ} (ha : a ≠ 0) :
    chartShrinkerResidual (a ^ 2 * τ) (a • F) e (a • y) x =
      a⁻¹ • chartShrinkerResidual τ F e y x := by
  rw [chartShrinkerResidual, chartShrinkerResidual, chartMeanCurvatureVector_ambient_smul _ _ _ hImm ha,
    chartNormalPosition_ambient_smul _ _ _ _ ha, smul_add, smul_smul, smul_smul]
  have heq : (2 * (a ^ 2 * τ))⁻¹ * a = a⁻¹ * (2 * τ)⁻¹ := by
    by_cases hτ : τ = 0
    · simp [hτ]
    · field_simp [ha,hτ]
  rw [heq]

/-- Dilating a Huisken-normalized shrinker by √2 gives Ilmanen's
unit negative-time shrinker equation, and conversely. -/
public theorem chartShrinkerResidual_sqrt_two_eq_zero_iff
    (F : X → E) (e : Fin 2 → X) (x : X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    chartShrinkerResidual 1 (Real.sqrt 2 • F) e 0 x = 0 ↔
      chartMeanCurvatureVector F e x + chartNormalPosition F e 0 x = 0 := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hτ : Real.sqrt 2 ^ 2 * (1/2 : ℝ) = 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h := chartShrinkerResidual_dilate (1/2) F e 0 x hImm hpos.ne'
  rw [hτ,smul_zero] at h
  rw [h,smul_eq_zero,or_iff_right (inv_ne_zero hpos.ne')]
  unfold chartShrinkerResidual
  norm_num

end LeanGeometry.Ilmanen1995
