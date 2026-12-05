module

public import LeanGeometry.Ilmanen1995.Fenchel
public import LeanGeometry.Ilmanen1995.InwardConormal
public import LeanGeometry.Ilmanen1995.RadialBoundarySecondFundamental
import LeanGeometry.Ilmanen1995.BoundaryCurvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Radial boundary curvature at arbitrary positive speed -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem contDiffAt_deriv_one {γ : ℝ → E} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    ContDiffAt ℝ 1 (deriv γ) s :=
  (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The curvature vector of a regular parametrized spherical curve has radial
pairing `-1`, independently of its speed. -/
public theorem inner_curveCurvatureVector_eq_neg_one_of_sphere
    {γ : ℝ → E} {s r : ℝ} (hγ : ContDiffAt ℝ 2 γ s) (hSpeed : deriv γ s ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = r) :
    ⟪γ s, curveCurvatureVector γ s⟫_ℝ = -1 := by
  let T : ℝ → E := fun t ↦ NormedSpace.normalize (deriv γ t)
  have hγ' := contDiffAt_deriv_one hγ
  have hT : DifferentiableAt ℝ T s :=
    (((hγ'.norm ℝ hSpeed).inv (norm_ne_zero_iff.mpr hSpeed)).smul hγ').differentiableAt one_ne_zero
  have hDiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t :=
    (hγ.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  have hTang : ∀ᶠ t in 𝓝 s, ⟪γ t, T t⟫_ℝ = 0 := by
    filter_upwards [hSphere.eventually_nhds, hDiff] with t ht hd
    have hc : HasDerivAt (fun u ↦ ‖γ u‖ ^ 2) 0 t :=
      (hasDerivAt_const t (r ^ 2)).congr_of_eventuallyEq
        (ht.mono fun _ hu ↦ congrArg (fun d : ℝ ↦ d ^ 2) hu)
    have h := hd.hasDerivAt.norm_sq.unique hc
    have h0 : ⟪γ t, deriv γ t⟫_ℝ = 0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
    simp only [T, NormedSpace.normalize, real_inner_smul_right, h0, mul_zero]
  have hc : HasDerivAt (fun t ↦ ⟪γ t, T t⟫_ℝ) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hTang
  have hEq := ((hγ.differentiableAt (by norm_num)).hasDerivAt.inner ℝ hT.hasDerivAt).unique hc
  have hPair : ⟪deriv γ s, T s⟫_ℝ = ‖deriv γ s‖ := by
    rw [show T s = ‖deriv γ s‖⁻¹ • deriv γ s from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hSpeed),
      one_mul]
  have hDT : ⟪γ s, deriv T s⟫_ℝ = -‖deriv γ s‖ := by rw [hPair] at hEq; linarith
  change ⟪γ s, ‖deriv γ s‖⁻¹ • deriv T s⟫_ℝ = -1
  rw [real_inner_smul_right, hDT, mul_neg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hSpeed)]

/-- Ilmanen's ambient spherical estimate, with the intrinsic curve
curvature vector and an arbitrary regular parametrization. -/
public theorem sphere_curveCurvatureVector_boundary_le
    {γ : ℝ → E} {s r : ℝ} (n : E) (hr : 0 < r) (hn : ‖n‖ = 1)
    (hγ : ContDiffAt ℝ 2 γ s) (hSpeed : deriv γ s ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = r) :
    let C := curveCurvatureVector γ s
    |⟪r⁻¹ • γ s, n⟫_ℝ| * ‖C‖ ≤ ‖C - ⟪C, n⟫_ℝ • n‖ + r⁻¹ := by
  intro C
  let e := r⁻¹ • γ s
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hSphere.self_of_nhds,
      inv_mul_cancel₀ hr.ne']
  have hRad : ⟪C, e⟫_ℝ = -r⁻¹ := by
    dsimp [e]
    have h : ⟪γ s, C⟫_ℝ = -1 := inner_curveCurvatureVector_eq_neg_one_of_sphere hγ hSpeed hSphere
    rw [real_inner_smul_right, real_inner_comm (γ s) C, h, mul_neg_one]
  calc
    _ ≤ ‖C - ⟪C, n⟫_ℝ • n - ⟪C, e⟫_ℝ • e‖ :=
      abs_inner_mul_norm_le_norm_sub_normal_components C n e hn he
    _ ≤ ‖C - ⟪C, n⟫_ℝ • n‖ + ‖⟪C, e⟫_ℝ • e‖ := norm_sub_le _ _
    _ = _ := by rw [norm_smul, he, mul_one, hRad, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

/-- The arbitrary-speed radial bound with the conormal and coarea factor
computed in the same material chart. -/
public theorem sphere_curveCurvatureVector_le_of_inward_radial_cut
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ X) {F : X → E} {x : X}
    (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0) (hImm : Function.Injective (fderiv ℝ F x))
    (hReg : fderiv ℝ (fun y ↦ ‖F y‖) x ≠ 0) (γ : ℝ → E) {s : ℝ}
    (hAt : γ s = F x) (hγ : ContDiffAt ℝ 2 γ s) (hSpeed : deriv γ s ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖γ t‖ = ‖F x‖) :
    let g := Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) x
    let n := -‖g‖⁻¹ • g
    let C := curveCurvatureVector γ s
    ‖g‖ * ‖C‖ ≤ ‖C - ⟪C, n⟫_ℝ • n‖ + ‖F x‖⁻¹ := by
  intro g n C
  obtain ⟨_, hn, _, _, hCoarea⟩ := inward_conormal_regular_radial_cut b hF hx hImm hReg
  have h := sphere_curveCurvatureVector_boundary_le n (norm_pos_iff.mpr hx) hn hγ hSpeed hSphere
  change |⟪‖F x‖⁻¹ • γ s, n⟫_ℝ| * ‖C‖ ≤ _ at h
  rw [hAt, hCoarea] at h
  exact h

private theorem curveCurvatureVector_orthogonal_unit_tangent {γ : ℝ → E} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s) (hSpeed : deriv γ s ≠ 0) :
    ⟪curveCurvatureVector γ s, NormedSpace.normalize (deriv γ s)⟫_ℝ = 0 := by
  let T : ℝ → E := fun t ↦ NormedSpace.normalize (deriv γ t)
  have hγ' := contDiffAt_deriv_one hγ
  have hT : DifferentiableAt ℝ T s :=
    (((hγ'.norm ℝ hSpeed).inv (norm_ne_zero_iff.mpr hSpeed)).smul hγ').differentiableAt one_ne_zero
  have hUnit : ∀ᶠ t in 𝓝 s, ‖T t‖ ^ 2 = 1 :=
    (hγ'.continuousAt.eventually_ne hSpeed).mono fun _ ht ↦ by
      rw [show ‖T _‖ = 1 from NormedSpace.norm_normalize ht, one_pow]
  have hConst : HasDerivAt (fun t ↦ ‖T t‖ ^ 2) 0 s :=
    (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hUnit
  have h := hT.hasDerivAt.norm_sq.unique hConst
  change ⟪‖deriv γ s‖⁻¹ • deriv T s, T s⟫_ℝ = 0
  rw [real_inner_smul_left, real_inner_comm (T s) (deriv T s),
    (mul_eq_zero.mp h).resolve_left two_ne_zero, mul_zero]

private theorem normalProjection_curveCurvatureVector
    [FiniteDimensional ℝ E] {γ : ℝ → E} {s : ℝ} (T : Submodule ℝ E)
    (hγ : ContDiffAt ℝ 2 γ s) (hSpeed : deriv γ s ≠ 0) (hTang : deriv γ s ∈ T) :
    Tᗮ.starProjection (curveCurvatureVector γ s) =
      (‖deriv γ s‖⁻¹ * ‖deriv γ s‖⁻¹) • Tᗮ.starProjection (deriv (deriv γ) s) := by
  let speedInv (t : ℝ) := ‖deriv γ t‖⁻¹
  have hγ' := contDiffAt_deriv_one hγ
  have hinv : DifferentiableAt ℝ speedInv s :=
    ((hγ'.norm ℝ hSpeed).inv (norm_ne_zero_iff.mpr hSpeed)).differentiableAt one_ne_zero
  have hD := (hinv.hasDerivAt.smul (hγ'.differentiableAt one_ne_zero).hasDerivAt).deriv
  change deriv (fun t ↦ NormedSpace.normalize (deriv γ t)) s = _ at hD
  rw [curveCurvatureVector, hD, map_smul, map_add, map_smul, map_smul,
    T.starProjection_orthogonal_apply_eq_zero hTang, smul_zero, add_zero, smul_smul]

/-- For a regular parametrization of the spherical boundary in a material
chart, its weighted ambient curvature is controlled by the actual full
second fundamental form. The unit tangent is computed from the actual
speed of the given curve. -/
public theorem radial_parametrized_boundary_curvature_le_chartSecondFundamental
    [FiniteDimensional ℝ E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (b : Module.Basis (Fin 2) ℝ X) {F : X → E} {ψ : ℝ → X} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (ψ s)) (hψ : ContDiffAt ℝ 2 ψ s)
    (hPoint : F (ψ s) ≠ 0) (hImm : Injective (fderiv ℝ F (ψ s)))
    (hReg : fderiv ℝ (fun y ↦ ‖F y‖) (ψ s) ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖(F ∘ ψ) t‖ = ‖F (ψ s)‖)
    (hSpeed : deriv (F ∘ ψ) s ≠ 0) :
    ‖Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) (ψ s)‖ * ‖curveCurvatureVector (F ∘ ψ) s‖ ≤
      Real.sqrt (chartSecondFundamentalSq F b (ψ s)) + ‖F (ψ s)‖⁻¹ := by
  let x := ψ s
  let γ := F ∘ ψ
  let D := fderiv ℝ F x
  let C := curveCurvatureVector γ s
  let k := ‖deriv γ s‖⁻¹
  let u := k • deriv ψ s
  let ρ (y : X) := ‖F y‖
  let g := Huisken1990.chartGradient F b ρ x
  let n := -‖g‖⁻¹ • g
  let T := LinearMap.range D.toLinearMap
  have hF₁ := hF.differentiableAt (by norm_num)
  have hψ₁ := hψ.differentiableAt (by norm_num)
  have hγ : ContDiffAt ℝ 2 γ s := hF.comp s hψ
  have hv : deriv γ s = D (deriv ψ s) := (hF₁.hasFDerivAt.comp_hasDerivAt s hψ₁.hasDerivAt).deriv
  have hu : D u = NormedSpace.normalize (deriv γ s) := by
    simp only [u, map_smul, ← hv, k, NormedSpace.normalize]
  have hUnit : ‖D u‖ = 1 := hu ▸ NormedSpace.norm_normalize hSpeed
  have hTang : ⟪C, D u⟫_ℝ = 0 := hu ▸ curveCurvatureVector_orthogonal_unit_tangent hγ hSpeed
  have hρ : fderiv ℝ ρ x (deriv ψ s) = 0 :=
    (((hF₁.norm ℝ hPoint).hasFDerivAt.comp_hasDerivAt s hψ₁.hasDerivAt)).unique
      ((hasDerivAt_const s ‖F (ψ s)‖).congr_of_eventuallyEq hSphere)
  obtain ⟨hnT, hn, hPair, ⟨w, hw, _⟩, _⟩ := inward_conormal_regular_radial_cut b hF₁ hPoint hImm hReg
  have hw' : D w = n := hw
  have hn' : ‖n‖ = 1 := hn
  have hnU : ⟪n, D u⟫_ℝ = 0 := by
    change ⟪n, D (k • deriv ψ s)⟫_ℝ = 0
    rw [map_smul, real_inner_smul_right, hPair, hρ, mul_zero, mul_zero]
  have hOrtho : Orthonormal ℝ (fun i : Fin 2 ↦ D (![u,w] i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪D u,D u⟫_ℝ = 1
      simp [hUnit]
    · change ⟪D u,D w⟫_ℝ = 0
      rw [hw', real_inner_comm, hnU]
    · change ⟪D w,D u⟫_ℝ = 0
      rwa [hw']
    · change ⟪D w,D w⟫_ℝ = 1
      simp [hw', hn']
  let e : Module.Basis (Fin 2) ℝ X := basisOfLinearIndependentOfCardEqFinrank
    (hOrtho.linearIndependent.of_comp D.toLinearMap) (Module.finrank_eq_card_basis b).symm
  have he : ⇑e = ![u,w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hSpan : Submodule.span ℝ (range (fun i : Fin 2 ↦ D (![u,w] i))) = T := by
    rw [← he, Set.range_comp' D e]
    change Submodule.span ℝ (D.toLinearMap '' range e) = LinearMap.range D.toLinearMap
    rw [← Submodule.map_span, e.span_eq, Submodule.map_top]
  have hProj : T.starProjection C = ⟪C,n⟫_ℝ • n := by
    apply T.eq_starProjection_of_mem_orthogonal (T.smul_mem _ hnT)
    rw [Submodule.mem_orthogonal']
    intro q hq
    have hKer : range (fun i : Fin 2 ↦ D (![u,w] i)) ⊆
        LinearMap.ker (innerSL ℝ (C - ⟪C,n⟫_ℝ • n)).toLinearMap := by
      rintro _ ⟨i,rfl⟩
      change ⟪C - ⟪C,n⟫_ℝ • n, D (![u,w] i)⟫_ℝ = 0
      fin_cases i
      · change ⟪C - ⟪C,n⟫_ℝ • n,D u⟫_ℝ = 0
        rw [inner_sub_left, real_inner_smul_left, hTang, hnU, mul_zero, sub_self]
      · change ⟪C - ⟪C,n⟫_ℝ • n,D w⟫_ℝ = 0
        rw [hw', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn',
          one_pow, mul_one, sub_self]
    apply (Submodule.span_le.mpr hKer)
    rwa [hSpan]
  have hNormC : C - ⟪C,n⟫_ℝ • n = chartNormalHessian F x b u u := by
    calc
      _ = Tᗮ.starProjection C := by rw [T.starProjection_orthogonal_val, hProj]
      _ = (k * k) • Tᗮ.starProjection (deriv (deriv γ) s) :=
        normalProjection_curveCurvatureVector T hγ hSpeed ⟨deriv ψ s, hv.symm⟩
      _ = (k * k) • chartNormalHessian F x b (deriv ψ s) (deriv ψ s) :=
        congrArg (fun z : E ↦ (k * k) • z) (normalProjection_deriv_deriv_chart_path b hF hψ)
      _ = _ := by simp only [u, chartNormalHessian, map_smul, _root_.smul_apply, smul_smul]
  have hL := sphere_curveCurvatureVector_le_of_inward_radial_cut b hF₁ hPoint hImm hReg γ rfl hγ hSpeed hSphere
  change ‖g‖ * ‖C‖ ≤ ‖C - ⟪C,n⟫_ℝ • n‖ + ‖F x‖⁻¹ at hL
  rw [hNormC] at hL
  exact hL.trans (add_le_add (norm_chartNormalHessian_self_le_sqrt_chartSecondFundamentalSq F b x u hImm hUnit) le_rfl)

end LeanGeometry.Ilmanen1995
