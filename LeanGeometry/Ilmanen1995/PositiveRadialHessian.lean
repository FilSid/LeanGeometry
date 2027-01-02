module

public import LeanGeometry.Ilmanen1995.RadialBoundarySecondFundamental
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive radial Hessian at critical points

On a smooth chart, the pointwise inequality |A| · |F − q| < 1 forces
all critical points of the squared radius to be strict minima.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set TauCeti
open scoped ContDiff InnerProductSpace Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {F : X → E} {x : X} {q : E}

/-- The first variation in material coordinates. -/
public theorem fderiv_chartRadialSq_apply (hF : DifferentiableAt ℝ F x) (v : X) :
    fderiv ℝ (fun y ↦ ‖F y - q‖ ^ 2 / 2) x v = ⟪fderiv ℝ F x v, F x - q⟫_ℝ := by
  have h := hF.hasFDerivAt.sub_const q
  have h' := (h.inner ℝ h).mul_const (1 / 2 : ℝ)
  rw [show (fun y ↦ ⟪F y - q, F y - q⟫_ℝ * (1 / 2 : ℝ)) =
    (fun y ↦ ‖F y - q‖ ^ 2 / 2) from funext fun y ↦ by rw [real_inner_self_eq_norm_sq]; ring] at h'
  rw [h'.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
  rw [real_inner_comm (F x - q)]
  ring

private theorem fderiv₂_chartRadialSq_apply (hF : ContDiffAt ℝ 2 F x) (u : X) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ‖F y - q‖ ^ 2 / 2)) x u u =
      ‖fderiv ℝ F x u‖ ^ 2 + ⟪fderiv ℝ (fderiv ℝ F) x u u, F x - q⟫_ℝ := by
  let f := fun y ↦ ‖F y - q‖ ^ 2 / 2
  have hf : ContDiffAt ℝ 2 f x := ((contDiff_norm_sq ℝ).contDiffAt.comp x (hF.sub (contDiffAt_const (c := q)))).div_const _
  have hL := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu := hD.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)
  have hR := hu.inner ℝ ((hF.differentiableAt two_ne_zero).hasFDerivAt.sub_const q)
  have he : (fun y ↦ fderiv ℝ f y u) =ᶠ[𝓝 x]
      (fun y ↦ ⟪fderiv ℝ F y u, F y - q⟫_ℝ) := by
    filter_upwards [hF.eventually (by norm_num)] with y hy
    exact fderiv_chartRadialSq_apply (hy.differentiableAt two_ne_zero) u
  have hL' := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u x)
  have heq := DFunLike.congr_fun (hL'.unique (hR.congr_of_eventuallyEq he)) u
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, map_zero,
    add_zero, zero_add, add_apply, zero_apply, ContinuousLinearMap.flip_apply, fderivInnerCLM_apply,
    real_inner_self_eq_norm_sq, f] using heq

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

private theorem strict_min_of_positive_hessian {g : X → ℝ} {U : Set X}
    (hx : U ∈ 𝓝 x) (hg : ContDiffOn ℝ ∞ g U) (hc : fderiv ℝ g x = 0)
    (hpos : ∀ u : X, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) x u u) :
    ∀ᶠ y in 𝓝 x, g y ≤ g x → y = x := by
  have hnd : IsNondegenerateCriticalPoint g x := by
    rw [isNondegenerateCriticalPoint_iff_separatingLeft]
    refine ⟨(hg.contDiffAt hx).of_le (by simp), hc, ?_⟩
    intro v hv
    exact by_contra fun hn ↦ (hpos v hn).ne' (hv v)
  obtain ⟨ψ, _, hxψ, hψ, _, _, hform⟩ := hnd.exists_morse_chart_of_contDiffOn
    (n := 1) hx (hg.of_le (by norm_num)) one_ne_zero
  filter_upwards [ψ.open_source.mem_nhds hxψ] with y hy hy'
  by_contra hne
  have hp := hpos (ψ y) (fun hz ↦ hne (ψ.injOn hy hxψ (hz.trans hψ.symm)))
  rw [hform y hy] at hy'
  linarith

/-- A scale-invariant curvature bound makes the squared distance locally
strictly minimal at every critical point, with no global regularity premise. -/
public theorem strict_min_chartRadialSq_of_critical {U : Set X}
    (b : Module.Basis (Fin 2) ℝ X) (hx : U ∈ 𝓝 x) (hF : ContDiffOn ℝ ∞ F U)
    (hi : Injective (fderiv ℝ F x))
    (hk : Real.sqrt (chartSecondFundamentalSq F b x) * ‖F x - q‖ < 1)
    (hc : fderiv ℝ (fun y ↦ ‖F y - q‖ ^ 2 / 2) x = 0) :
    ∀ᶠ y in 𝓝 x, ‖F y - q‖ ^ 2 / 2 ≤ ‖F x - q‖ ^ 2 / 2 → y = x := by
  let g := fun y ↦ ‖F y - q‖ ^ 2 / 2
  have hF' : ContDiffAt ℝ 2 F x := (hF.contDiffAt hx).of_le (by simp)
  have hg : ContDiffOn ℝ ∞ g U :=
    ((contDiff_norm_sq ℝ).comp_contDiffOn (hF.sub (contDiffOn_const (c := q)))).div_const _
  let T := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (b i))
  have hproj : Tᗮ.starProjection (F x - q) = F x - q := by
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [Submodule.mem_orthogonal']
    have hker : T ≤ LinearMap.ker (innerSL ℝ (F x - q)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change ⟪F x - q, fderiv ℝ F x (b i)⟫_ℝ = 0
      rw [real_inner_comm, ← fderiv_chartRadialSq_apply (hF'.differentiableAt two_ne_zero), hc]
      rfl
    exact fun _ hw ↦ hker hw
  let H := fderiv ℝ (fderiv ℝ g) x
  have Hunit (u : X) (hu : ‖fderiv ℝ F x u‖ = 1) : 0 < H u u := by
    have hbd := norm_chartNormalHessian_self_le_sqrt_chartSecondFundamentalSq F b x u hi hu
    have hlt := ((abs_real_inner_le_norm (chartNormalHessian F x b u u) (F x - q)).trans
      (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))).trans_lt hk
    change |⟪Tᗮ.starProjection (fderiv ℝ (fderiv ℝ F) x u u), F x - q⟫_ℝ| < 1 at hlt
    rw [Tᗮ.inner_starProjection_left_eq_right, hproj] at hlt
    unfold H g
    rw [fderiv₂_chartRadialSq_apply hF', hu, one_pow]
    linarith [(abs_lt.mp hlt).1]
  refine strict_min_of_positive_hessian hx hg hc ?_
  intro v hv
  have hn : 0 < ‖fderiv ℝ F x v‖ :=
    norm_pos_iff.mpr fun hz ↦ hv (hi (hz.trans (map_zero _).symm))
  let t := ‖fderiv ℝ F x v‖⁻¹
  have hp := Hunit (t • v) (by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne')
  simp only [map_smul, smul_apply, smul_eq_mul] at hp
  have ht := (inv_pos.mpr hn).le
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp ht) ht

end LeanGeometry.Ilmanen1995
