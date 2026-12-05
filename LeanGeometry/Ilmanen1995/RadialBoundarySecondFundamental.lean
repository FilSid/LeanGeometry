module

public import LeanGeometry.Ilmanen1995.InwardConormal
public import LeanGeometry.Ilmanen1995.MaterialSecondFundamental
public import LeanGeometry.Ilmanen1995.Fenchel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The second fundamental form bound on an actual sphere boundary

The normal part of the acceleration of a unit-speed level curve is the
normal Hessian in its material velocity. Its norm is bounded by the full
second fundamental form norm.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
private theorem span_chartTangent_eq_range (F : X → E) (x : X)
    (b : Module.Basis (Fin 2) ℝ X) :
    Submodule.span ℝ (range (fun i ↦ fderiv ℝ F x (b i))) =
      LinearMap.range (fderiv ℝ F x).toLinearMap := by
  rw [Set.range_comp' (fderiv ℝ F x) b]
  change Submodule.span ℝ ((fderiv ℝ F x).toLinearMap '' range b) = _
  rw [← Submodule.map_span, b.span_eq, Submodule.map_top]

/-- Evaluation of the normal Hessian twice on an induced unit vector is
bounded by the Hilbert–Schmidt norm of the second fundamental form. -/
public theorem norm_chartNormalHessian_self_le_sqrt_chartSecondFundamentalSq
    (F : X → E) (b : Module.Basis (Fin 2) ℝ X) (x u : X)
    (hImm : Injective (fderiv ℝ F x)) (hUnit : ‖fderiv ℝ F x u‖ = 1) :
    ‖chartNormalHessian F x b u u‖ ≤ Real.sqrt (chartSecondFundamentalSq F b x) := by
  let L := (fderiv ℝ F x).toLinearMap
  let T := LinearMap.range L
  let A := LinearEquiv.ofInjective L hImm
  let w : T := A u
  let f : Fin 2 → T := fun _ ↦ w
  let S : Set (Fin 2) := {0}
  have hOn : Orthonormal ℝ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext ((mem_singleton_iff.mp i.property).trans
      (mem_singleton_iff.mp j.property).symm)
    rw [ite_eq_left hij]
    change ⟪w,w⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, show ‖w‖ = ‖fderiv ℝ F x u‖ from rfl, hUnit, one_pow]
  have hDim : Module.finrank ℝ T = Fintype.card (Fin 2) :=
    A.finrank_eq.symm.trans (Module.finrank_eq_card_basis b)
  obtain ⟨d,hd⟩ := hOn.exists_orthonormalBasis_extension_of_card_eq hDim
  let e := d.toBasis.map A.symm
  have hA (i : Fin 2) : fderiv ℝ F x (e i) = (d i : E) := by
    change (A (A.symm (d i)) : E) = (d i : E)
    rw [A.apply_symm_apply]
  have he : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i)) := by
    simp only [hA]
    exact d.orthonormal
  have hU : e 0 = u := by
    change A.symm (d 0) = u
    rw [hd 0 (mem_singleton 0)]
    exact A.symm_apply_apply u
  have hProj : chartNormalHessian F x b u u = chartNormalHessian F x e u u := by
    exact congrArg (fun B : Submodule ℝ E ↦ Bᗮ.starProjection (fderiv ℝ (fderiv ℝ F) x u u))
      ((span_chartTangent_eq_range F x b).trans (span_chartTangent_eq_range F x e).symm)
  rw [hProj, ← hU, chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F b e x he]
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ∑ j, ‖chartNormalHessian F x e (e 0) (e j)‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    _ ≤ _ := by
      have hNN (i : Fin 2) : 0 ≤ ∑ j, ‖chartNormalHessian F x e (e i) (e j)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact Finset.single_le_sum (fun i _ ↦ hNN i) (Finset.mem_univ (0 : Fin 2))

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_deriv_eq_fderiv₂ {γ : ℝ → E} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ s) :
    HasDerivAt (deriv γ) (fderiv ℝ (fderiv ℝ γ) s 1 1) s := by
  have hD := (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change HasDerivAt (fun y ↦ fderiv ℝ γ y 1) _ s
  simpa only [deriv, map_zero, add_zero] using hD.hasDerivAt.clm_apply (hasDerivAt_const s (1 : ℝ))

/-- The normal projection kills the chart-coordinate acceleration. The
remaining acceleration is exactly the second fundamental form applied
twice to the material velocity. -/
public theorem normalProjection_deriv_deriv_chart_path
    (b : Module.Basis (Fin 2) ℝ X) {F : X → E} {ψ : ℝ → X} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (ψ s)) (hψ : ContDiffAt ℝ 2 ψ s) :
    ((LinearMap.range (fderiv ℝ F (ψ s)).toLinearMap)ᗮ).starProjection
      (deriv (deriv (F ∘ ψ)) s) = chartNormalHessian F (ψ s) b (deriv ψ s) (deriv ψ s) := by
  let T := LinearMap.range (fderiv ℝ F (ψ s)).toLinearMap
  rw [(hasDerivAt_deriv_eq_fderiv₂ (hF.comp s hψ)).deriv,
    fderiv₂_chart_comp hψ hF]
  change Tᗮ.starProjection
    (fderiv ℝ F (ψ s) (fderiv ℝ (fderiv ℝ ψ) s 1 1) +
      fderiv ℝ (fderiv ℝ F) (ψ s) (deriv ψ s) (deriv ψ s)) = _
  have hTan : fderiv ℝ F (ψ s) (fderiv ℝ (fderiv ℝ ψ) s 1 1) ∈ T := ⟨_,rfl⟩
  have hZero := T.starProjection_orthogonal_apply_eq_zero hTan
  rw [map_add, hZero, zero_add]
  exact congrArg (fun B : Submodule ℝ E ↦ Bᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) (ψ s) (deriv ψ s) (deriv ψ s)))
      (span_chartTangent_eq_range F (ψ s) b).symm


/-- Ilmanen's weighted pointwise sphere boundary estimate for an actual
unit-speed immersed chart path. The normal term is bounded by the full
norm of the second fundamental form of the immersed surface. -/
public theorem radial_boundary_curvature_le_chartSecondFundamental
    (b : Module.Basis (Fin 2) ℝ X) {F : X → E} {ψ : ℝ → X} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (ψ s)) (hψ : ContDiffAt ℝ 2 ψ s)
    (hPoint : F (ψ s) ≠ 0) (hImm : Injective (fderiv ℝ F (ψ s)))
    (hReg : fderiv ℝ (fun y ↦ ‖F y‖) (ψ s) ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖(F ∘ ψ) t‖ = ‖F (ψ s)‖)
    (hSpeed : ∀ᶠ t in 𝓝 s, ‖deriv (F ∘ ψ) t‖ = 1) :
    ‖Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) (ψ s)‖ * ‖deriv (deriv (F ∘ ψ)) s‖ ≤
      Real.sqrt (chartSecondFundamentalSq F b (ψ s)) + ‖F (ψ s)‖⁻¹ := by
  let x := ψ s
  let γ := F ∘ ψ
  let D := fderiv ℝ F x
  let u := deriv ψ s
  let a := deriv (deriv γ) s
  let ρ (y : X) := ‖F y‖
  let g := Huisken1990.chartGradient F b ρ x
  let n := -‖g‖⁻¹ • g
  let T := LinearMap.range D.toLinearMap
  have hF₁ := hF.differentiableAt (by norm_num)
  have hψ₁ := hψ.differentiableAt (by norm_num)
  have hγ : ContDiffAt ℝ 2 γ s := hF.comp s hψ
  have hγdiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ γ t :=
    (hγ.eventually (by norm_num)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)
  have hu : deriv γ s = D u := (hF₁.hasFDerivAt.comp_hasDerivAt s hψ₁.hasDerivAt).deriv
  have ha : HasDerivAt (deriv γ) a s := by
    unfold a
    rw [(hasDerivAt_deriv_eq_fderiv₂ hγ).deriv]
    exact hasDerivAt_deriv_eq_fderiv₂ hγ
  have hTang : ⟪a, D u⟫_ℝ = 0 := by
    have hConst : HasDerivAt (fun t ↦ ‖deriv γ t‖ ^ 2) 0 s :=
      (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (hSpeed.mono fun t ht ↦ by
          change ‖deriv γ t‖ ^ 2 = 1
          rw [show ‖deriv γ t‖ = 1 from ht, one_pow])
    have h := ha.norm_sq.unique hConst
    rw [← hu, real_inner_comm]
    linarith only [h]
  have hρ : fderiv ℝ ρ x u = 0 := by
    have hρdiff : DifferentiableAt ℝ ρ x := hF₁.norm ℝ hPoint
    have hh := hρdiff.hasFDerivAt.comp_hasDerivAt s hψ₁.hasDerivAt
    exact hh.unique ((hasDerivAt_const s ‖F (ψ s)‖).congr_of_eventuallyEq hSphere)
  obtain ⟨hnT,hn,hPair,⟨w,hw,_⟩,_⟩ := inward_conormal_regular_radial_cut b hF₁ hPoint hImm hReg
  have hw' : D w = n := hw
  have hn' : ‖n‖ = 1 := hn
  have hu' : ‖D u‖ = 1 := hu ▸ hSpeed.self_of_nhds
  have hnU : ⟪n,D u⟫_ℝ = 0 := by
    rw [hPair u, hρ, mul_zero]
  have hUn : ⟪D u,n⟫_ℝ = 0 := (real_inner_comm _ _).trans hnU
  have hOrtho : Orthonormal ℝ (fun i : Fin 2 ↦ D (![u,w] i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪D u,D u⟫_ℝ = 1
      simp [hu']
    · change ⟪D u,D w⟫_ℝ = 0
      rwa [hw']
    · change ⟪D w,D u⟫_ℝ = 0
      rwa [hw']
    · change ⟪D w,D w⟫_ℝ = 1
      simp [hw', hn']
  let e : Module.Basis (Fin 2) ℝ X :=
    basisOfLinearIndependentOfCardEqFinrank
      (hOrtho.linearIndependent.of_comp D.toLinearMap) (Module.finrank_eq_card_basis b).symm
  have he : ⇑e = ![u,w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hSpan : Submodule.span ℝ (range (fun i : Fin 2 ↦ D (![u,w] i))) = T := by
    simpa only [he] using span_chartTangent_eq_range F x e
  have hProj : T.starProjection a = ⟪a,n⟫_ℝ • n := by
    apply T.eq_starProjection_of_mem_orthogonal (T.smul_mem _ hnT)
    rw [Submodule.mem_orthogonal']
    intro q hq
    have hKer : range (fun i : Fin 2 ↦ D (![u,w] i)) ⊆
        LinearMap.ker (innerSL ℝ (a - ⟪a,n⟫_ℝ • n)).toLinearMap := by
      rintro _ ⟨i,rfl⟩
      change ⟪a - ⟪a,n⟫_ℝ • n, D (![u,w] i)⟫_ℝ = 0
      fin_cases i
      · change ⟪a - ⟪a,n⟫_ℝ • n,D u⟫_ℝ = 0
        rw [inner_sub_left, real_inner_smul_left, hTang, hnU, mul_zero, sub_self]
      · change ⟪a - ⟪a,n⟫_ℝ • n,D w⟫_ℝ = 0
        rw [hw', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn',
          one_pow, mul_one, sub_self]
    apply (Submodule.span_le.mpr hKer)
    rwa [hSpan]
  have hNormAcc : a - ⟪a,n⟫_ℝ • n = chartNormalHessian F x b u u := by
    calc
      _ = Tᗮ.starProjection a := by rw [T.starProjection_orthogonal_val, hProj]
      _ = _ := normalProjection_deriv_deriv_chart_path b hF hψ
  have hL := sphere_curve_curvature_le_of_inward_radial_cut b hF₁ hPoint hImm hReg γ rfl
    hSphere hγdiff ha hSpeed.self_of_nhds
  change ‖g‖ * ‖a‖ ≤ ‖a - ⟪a,n⟫_ℝ • n‖ + ‖F x‖⁻¹ at hL
  rw [hNormAcc] at hL
  exact hL.trans (add_le_add
    (norm_chartNormalHessian_self_le_sqrt_chartSecondFundamentalSq F b x u hImm hu') le_rfl)


/-- The same weighted pointwise estimate in the arclength curvature-vector
convention used by the boundary component integrals. -/
public theorem radial_boundary_curveCurvatureVector_le_chartSecondFundamental
    (b : Module.Basis (Fin 2) ℝ X) {F : X → E} {ψ : ℝ → X} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (ψ s)) (hψ : ContDiffAt ℝ 2 ψ s)
    (hPoint : F (ψ s) ≠ 0) (hImm : Injective (fderiv ℝ F (ψ s)))
    (hReg : fderiv ℝ (fun y ↦ ‖F y‖) (ψ s) ≠ 0)
    (hSphere : ∀ᶠ t in 𝓝 s, ‖(F ∘ ψ) t‖ = ‖F (ψ s)‖)
    (hSpeed : ∀ᶠ t in 𝓝 s, ‖deriv (F ∘ ψ) t‖ = 1) :
    ‖Huisken1990.chartGradient F b (fun y ↦ ‖F y‖) (ψ s)‖ * ‖curveCurvatureVector (F ∘ ψ) s‖ ≤
      Real.sqrt (chartSecondFundamentalSq F b (ψ s)) + ‖F (ψ s)‖⁻¹ := by
  rw [curveCurvatureVector_eq_deriv_deriv_of_unit_speed (F ∘ ψ) hSpeed]
  exact radial_boundary_curvature_le_chartSecondFundamental b hF hψ hPoint hImm hReg hSphere hSpeed

end LeanGeometry.Ilmanen1995
