module

public import LeanGeometry.Ilmanen1995.RegularBallBoundaryMajorant
import all LeanGeometry.Ilmanen1995.RadialParametrizedCurvature
import Mathlib.Tactic.Linarith

/-! # Signed radial curvature and its error from the normal Hessian -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff InnerProductSpace ENNReal Manifold unitInterval

local notation "Plane" => ℝ × ℝ
local notation "std" => Module.Basis.finTwoProd ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem radial_signed_curvature_error
    {F : Plane → E} {ψ : ℝ → Plane} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (ψ s)) (hψ : ContDiffAt ℝ 2 ψ s)
    (hPoint : F (ψ s) ≠ 0) (hImm : Injective (fderiv ℝ F (ψ s)))
    (hSphere : ∀ᶠ t in 𝓝 s, ‖(F ∘ ψ) t‖ = ‖F (ψ s)‖)
    (hSpeed : deriv (F ∘ ψ) s ≠ 0) :
    let g := Huisken1990.chartGradient F std (fun w ↦ ‖F w‖) (ψ s)
    let C := curveCurvatureVector (F ∘ ψ) s
    ‖g‖ ≤ 1 ∧ |⟪C,g⟫_ℝ + ‖F (ψ s)‖⁻¹| ≤ Real.sqrt (chartSecondFundamentalSq F std (ψ s)) := by
  intro g C
  let γ := F ∘ ψ
  let x := ψ s
  let D := fderiv ℝ F x
  let T := LinearMap.range D.toLinearMap
  let k := ‖deriv γ s‖⁻¹
  let u := k • deriv ψ s
  let v := ‖F x‖⁻¹ • F x
  have hF₁ := hF.differentiableAt (by norm_num)
  have hψ₁ := hψ.differentiableAt (by norm_num)
  have hγ : ContDiffAt ℝ 2 γ s := hF.comp s hψ
  have hv : deriv γ s = D (deriv ψ s) := (hF₁.hasFDerivAt.comp_hasDerivAt s hψ₁.hasDerivAt).deriv
  have hu : D u = NormedSpace.normalize (deriv γ s) := by
    simp only [u, map_smul, ← hv, k, NormedSpace.normalize]
  have hUnit : ‖D u‖ = 1 := hu ▸ NormedSpace.norm_normalize hSpeed
  have hN : Tᗮ.starProjection C = chartNormalHessian F x std u u := by
    calc
      _ = (k * k) • Tᗮ.starProjection (deriv (deriv γ) s) :=
        normalProjection_curveCurvatureVector T hγ hSpeed ⟨deriv ψ s, hv.symm⟩
      _ = (k * k) • chartNormalHessian F x std (deriv ψ s) (deriv ψ s) :=
        congrArg (fun z : E ↦ (k * k) • z) (normalProjection_deriv_deriv_chart_path std hF hψ)
      _ = _ := by simp only [u, chartNormalHessian, map_smul, _root_.smul_apply, smul_smul]
  have hg : g = T.starProjection v := chartGradient_norm_eq_starProjection std hF₁ hPoint hImm
  have hv1 : ‖v‖ = 1 := NormedSpace.norm_normalize hPoint
  have hcv : ⟪C,v⟫_ℝ = -‖F x‖⁻¹ := by
    rw [real_inner_comm,real_inner_smul_left]
    have hp : ⟪F x,C⟫_ℝ = -1 := inner_curveCurvatureVector_eq_neg_one_of_sphere hγ hSpeed hSphere
    rw [hp,mul_neg_one]
  refine ⟨hg ▸ ?_,?_⟩
  · exact (T.norm_starProjection_apply_le v).trans hv1.le
  have hpair : ⟪Tᗮ.starProjection C,v⟫_ℝ = -(⟪C,g⟫_ℝ + ‖F x‖⁻¹) := by
    rw [T.starProjection_orthogonal_val,inner_sub_left,hcv,hg,T.inner_starProjection_left_eq_right]
    ring
  rw [← abs_neg,← hpair,hN]
  apply (abs_real_inner_le_norm _ _).trans
  rw [hv1,mul_one]
  exact norm_chartNormalHessian_self_le_sqrt_chartSecondFundamentalSq F std x u hImm hUnit

omit [FiniteDimensional ℝ E] in
private theorem signed_curvature_lower {g C : E} {r A : ℝ}
    (hr : 0 < r) (hg : ‖g‖ ≤ 1) (h : |⟪C,g⟫_ℝ + r⁻¹| ≤ A) :
    ‖g‖ / r ≤ ⟪C, -‖g‖⁻¹ • g⟫_ℝ + A / ‖g‖ := by
  by_cases h0 : g = 0
  · simp [h0]
  have h1 : ‖g‖^2 ≤ 1 := (pow_le_one₀ (norm_nonneg _) hg)
  rw [real_inner_smul_right,neg_mul,inv_mul_eq_div,← neg_div,← add_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr h0)).mpr
  rw [div_mul_eq_mul_div,← sq]
  exact (div_le_div_of_nonneg_right h1 hr.le).trans (by
    rw [one_div]
    linarith only [(le_abs_self _).trans h])

omit [FiniteDimensional ℝ E] in
private theorem curveCurvatureVector_sub_const (γ : ℝ → E) (s : ℝ) (y : E) :
    curveCurvatureVector (fun t ↦ γ t-y) s = curveCurvatureVector γ s := by
  have h : deriv (fun t ↦ γ t-y) = deriv γ := funext fun _ ↦ deriv_sub_const _
  simp only [curveCurvatureVector,h]

end LeanGeometry.Ilmanen1995
