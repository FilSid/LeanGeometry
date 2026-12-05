module

public import LeanGeometry.Huisken1990.MaterialGradient
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import LeanGeometry.Ilmanen1995.BoundaryCurvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward conormal of a regular radial cut -/

namespace LeanGeometry.Ilmanen1995

open Function
open scoped InnerProductSpace Topology

variable {X E ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

/-- The derivative of the material radial function pairs the immersed tangent
vector with the outward unit radial vector. -/
public theorem fderiv_norm_comp_apply_eq_inner {F : X → E} {x : X}
    (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0) (v : X) :
    fderiv ℝ (fun y ↦ ‖F y‖) x v =
      ⟪‖F x‖⁻¹ • F x, fderiv ℝ F x v⟫_ℝ := by
  have hsq₁ := fderiv_fun_pow 2 (hF.norm ℝ hx)
  have hsq₂ := (hF.hasFDerivAt.norm_sq).fderiv
  have hv := DFunLike.congr_fun (hsq₁.symm.trans hsq₂) v
  have hr : ‖F x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [Nat.reduceSub, pow_one, two_nsmul, smul_apply, smul_eq_mul,
    add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hv
  rw [real_inner_smul_left]
  field_simp [hr]
  linarith only [hv]

/-- The induced material gradient of radius is the orthogonal tangent
projection of the unit radial vector. -/
public theorem chartGradient_norm_eq_starProjection [FiniteDimensional ℝ E] (b : Module.Basis ι ℝ X)
    {F : X → E} {x : X} (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hImm : Injective (fderiv ℝ F x)) :
    let T := LinearMap.range (fderiv ℝ F x).toLinearMap
    Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) x =
      T.starProjection (‖F x‖⁻¹ • F x) := by
  obtain ⟨hG, hPair⟩ := Huisken1990.chartGradient_spec_basis b F (fun y ↦ ‖F y‖) x hImm
  dsimp only
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hG
  rintro _ ⟨v, rfl⟩
  rw [inner_sub_left]
  exact sub_eq_zero.mpr ((fderiv_norm_comp_apply_eq_inner hF hx v).symm.trans (hPair v).symm)

/-- At a positive regular radius the negative normalized induced gradient is
the inward unit conormal. It annihilates every tangent to the radial fiber,
has a tangent lift that strictly decreases radius, and gives the exact
coarea factor in the spherical boundary curvature inequality. -/
public theorem inward_conormal_regular_radial_cut (b : Module.Basis ι ℝ X)
    {F : X → E} {x : X} (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hImm : Injective (fderiv ℝ F x)) (hReg : fderiv ℝ (fun y ↦ ‖F y‖) x ≠ 0) :
    let ρ := fun y ↦ ‖F y‖
    let g := Huisken1990.chartGradient F b ρ x
    let n := -‖g‖⁻¹ • g
    let T := LinearMap.range (fderiv ℝ F x).toLinearMap
    n ∈ T ∧ ‖n‖ = 1 ∧
      (∀ v, ⟪n, fderiv ℝ F x v⟫_ℝ = -‖g‖⁻¹ * fderiv ℝ ρ x v) ∧
      (∃ v, fderiv ℝ F x v = n ∧ fderiv ℝ ρ x v = -‖g‖) ∧
      |⟪‖F x‖⁻¹ • F x, n⟫_ℝ| = ‖g‖ := by
  dsimp only
  let ρ := fun y ↦ ‖F y‖
  let g := Huisken1990.chartGradient F b ρ x
  let n := -‖g‖⁻¹ • g
  let T := LinearMap.range (fderiv ℝ F x).toLinearMap
  obtain ⟨hG, hPair⟩ := Huisken1990.chartGradient_spec_basis b F ρ x hImm
  have hnG : g ≠ 0 := by
    intro hg
    apply hReg
    apply ContinuousLinearMap.ext
    intro v
    rw [← hPair v, show Huisken1990.chartGradient F b ρ x = 0 from hg, inner_zero_left, zero_apply]
  have hNorm : 0 < ‖g‖ := norm_pos_iff.mpr hnG
  have hn : n ∈ T := T.smul_mem _ hG
  have hUnit : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hNorm),
      inv_mul_cancel₀ hNorm.ne']
  have hIn (v : X) : ⟪n, fderiv ℝ F x v⟫_ℝ = -‖g‖⁻¹ * fderiv ℝ ρ x v := by
    dsimp only [n]
    rw [real_inner_smul_left, hPair v]
  obtain ⟨v, hv'⟩ : ∃ v, fderiv ℝ F x v = n := hn
  have hV : fderiv ℝ ρ x v = -‖g‖ := by
    have h := hPair v
    rw [hv'] at h
    change ⟪g, -‖g‖⁻¹ • g⟫_ℝ = _ at h
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    rw [← h]
    field_simp [hNorm.ne']
  change n ∈ T ∧ ‖n‖ = 1 ∧ _ ∧ _ ∧ _
  refine ⟨T.smul_mem _ hG, hUnit, hIn, ⟨v, hv', hV⟩, ?_⟩
  change |⟪‖F x‖⁻¹ • F x, n⟫_ℝ| = ‖g‖
  rw [← hv', ← fderiv_norm_comp_apply_eq_inner hF hx]
  change |fderiv ℝ ρ x v| = ‖g‖
  rw [hV, abs_neg, abs_of_nonneg (norm_nonneg _)]

/-- Equation (13) with the actual induced radial gradient as the coarea
factor and the actual inward unit conormal in the tangential curvature term. -/
public theorem sphere_curve_curvature_le_of_inward_radial_cut
    (b : Module.Basis ι ℝ X) {F : X → E} {x : X}
    (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0) (hImm : Injective (fderiv ℝ F x))
    (hReg : fderiv ℝ (fun y ↦ ‖F y‖) x ≠ 0) (γ : ℝ → E) {s : ℝ} {a : E}
    (hAt : γ s = F x)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = ‖F x‖)
    (hDiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t)
    (hAccel : HasDerivAt (deriv γ) a s)
    (hSpeed : ‖deriv γ s‖ = 1) :
    let g := Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) x
    let n := -‖g‖⁻¹ • g
    ‖g‖ * ‖a‖ ≤ ‖a - ⟪a, n⟫_ℝ • n‖ + ‖F x‖⁻¹ := by
  let g := Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) x
  let n := -‖g‖⁻¹ • g
  obtain ⟨_, hn, _, _, hcoarea⟩ := inward_conormal_regular_radial_cut b hF hx hImm hReg
  have h := sphere_curve_boundary_curvature_le γ n (norm_pos_iff.mpr hx) hn hSphere hDiff hAccel hSpeed
  rw [hAt, hcoarea] at h
  exact h

end LeanGeometry.Ilmanen1995
