module

public import LeanGeometry.Ilmanen1995.ShrinkerGraphMaximum
public import LeanGeometry.Ilmanen1995.ChartShrinker
public import LeanGeometry.Ilmanen1995.MaterialMeanCurvature
public import LeanGeometry.Ilmanen1995.MaterialSheetPhases
public import LeanGeometry.Ilmanen1995.UnitComponentSmoothGraphs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bridging smooth surface shrinker charts to classical shrinker graphs

For Ilmanen (1995), Theorem 2. This module proves:
1. A scalar graph `frameGraphParam e u y = y.1 • e 0 + y.2 • e 1 + u y • e 2`
   in an ambient orthonormal frame `e : OrthonormalBasis (Fin 3) ℝ E` satisfies
   `chartShrinkerResidual 1 (frameGraphParam e u) frame 0 x = 0` if and only if
   the classical non-parametric shrinker PDE of `IsClassicalShrinkerGraphOn` holds
   at `x`.
2. Reparametrization invariance of `chartShrinkerResidual` under `C²` local
   diffeomorphisms of `ℝ × ℝ`.
3. Origin-shift translation for graphs centered at an arbitrary basepoint `p₀`.
4. Common-frame reparametrization via the Inverse Function Theorem and strong
   comparison coincidence for two smooth shrinker sheets (including
   `HasUnitSmoothShrinkerGraphAt` from `UnitComponentSmoothGraphs.lean`)
   sharing a contact point and tangent plane. -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped BigOperators ContDiff InnerProductSpace Matrix

local notation "Plane" => ℝ × ℝ
local notation "e₁" => ((1, 0) : Plane)
local notation "e₂" => ((0, 1) : Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Helper lemmas for tangent spans and orthogonal projections -/

private def stdPlaneBasis : Module.Basis (Fin 2) ℝ Plane :=
  Module.Basis.ofEquivFun
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun v ↦ (v 0, v 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      left_inv := fun _ ↦ by ext <;> rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

private theorem stdPlaneBasis_apply (i : Fin 2) : stdPlaneBasis i = frame i := by
  fin_cases i <;> simp [stdPlaneBasis, Module.Basis.ofEquivFun]

omit [FiniteDimensional ℝ E] in
private theorem span_frame_eq_range (G : Plane → E) (z : Plane) :
    Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G z (frame i)) =
      LinearMap.range (fderiv ℝ G z).toLinearMap := by
  have himg : (range fun i : Fin 2 ↦ fderiv ℝ G z (frame i)) =
      (fderiv ℝ G z).toLinearMap '' range stdPlaneBasis := by
    ext w
    simp only [mem_range, mem_image, exists_exists_eq_and, stdPlaneBasis_apply]
    rfl
  rw [himg, ← Submodule.map_span, stdPlaneBasis.span_eq, Submodule.map_top]

private theorem starProjection_orth_congr {L₁ L₂ : Submodule ℝ E}
    (h : L₁ = L₂) (z : E) :
    L₁ᗮ.starProjection z = L₂ᗮ.starProjection z := by
  subst h
  rfl

private theorem chartNormalPosition_congr {F G : Plane → E} {x : Plane} {y : E}
    (hval : F x = G x) (hf : fderiv ℝ F x = fderiv ℝ G x) :
    chartNormalPosition F frame y x = chartNormalPosition G frame y x := by
  unfold chartNormalPosition
  rw [hval]
  exact starProjection_orth_congr (by rw [hf]) _

private theorem chartMeanCurvatureVector_inner_orth {G : Plane → E} {x : Plane} {ν : E}
    (hν : ν ∈ (Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G x (frame i)))ᗮ) :
    ⟪ν, chartMeanCurvatureVector G frame x⟫_ℝ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (Matrix.gram ℝ (fun k : Fin 2 ↦ fderiv ℝ G x (frame k)))⁻¹ i j *
          ⟪ν, fderiv ℝ (fderiv ℝ G) x (frame i) (frame j)⟫_ℝ := by
  let T := Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G x (frame i))
  have hproj (z : E) : ⟪ν, Tᗮ.starProjection z⟫_ℝ = ⟪ν, z⟫_ℝ := by
    have horth : ⟪ν, z - Tᗮ.starProjection z⟫_ℝ = 0 :=
      Submodule.sub_starProjection_mem_orthogonal z ν hν
    rw [inner_sub_right] at horth
    linarith
  change ⟪ν, Tᗮ.starProjection _⟫_ℝ = _
  rw [hproj, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right]

private theorem chartNormalPosition_inner_orth {G : Plane → E} {x : Plane} {y ν : E}
    (hν : ν ∈ (Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G x (frame i)))ᗮ) :
    ⟪ν, chartNormalPosition G frame y x⟫_ℝ = ⟪ν, G x - y⟫_ℝ := by
  let T := Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G x (frame i))
  have horth : ⟪ν, (G x - y) - Tᗮ.starProjection (G x - y)⟫_ℝ = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (G x - y) ν hν
  rw [inner_sub_right] at horth
  change ⟪ν, Tᗮ.starProjection (G x - y)⟫_ℝ = _
  linarith

/-! ### Orthonormal-frame graph parametrization and affine origin shift -/

/-- Graph parametrization over the first two vectors of an ambient orthonormal
3-frame `e`, centered at the ambient origin `0`. -/
@[expose] public noncomputable def frameGraphParam
    (e : OrthonormalBasis (Fin 3) ℝ E) (u : Plane → ℝ) (y : Plane) : E :=
  y.1 • e 0 + y.2 • e 1 + u y • e 2

/-- Orthogonal projection onto the first two coordinates of `e`. -/
@[expose] public noncomputable def frameCoord
    (e : OrthonormalBasis (Fin 3) ℝ E) : E →L[ℝ] Plane :=
  (innerSL ℝ (e 0)).prod (innerSL ℝ (e 1))

/-- Ambient splitting `E ≃L[ℝ] (ℝ × ℝ) × ℝ` induced by an orthonormal 3-frame `e`. -/
@[expose] public noncomputable def frameEquiv
    (e : OrthonormalBasis (Fin 3) ℝ E) : E ≃L[ℝ] Plane × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ ((⟪z, e 0⟫_ℝ, ⟪z, e 1⟫_ℝ), ⟪z, e 2⟫_ℝ)
      invFun := fun p ↦ p.1.1 • e 0 + p.1.2 • e 1 + p.2 • e 2
      map_add' := fun _ _ ↦ by simp [inner_add_left]
      map_smul' := fun _ _ ↦ by simp [real_inner_smul_left]
      left_inv := fun z ↦ by
        have hsum := e.sum_repr' z
        rw [Fin.sum_univ_three] at hsum
        simpa only [real_inner_comm] using hsum
      right_inv := fun p ↦ by
        have ho := e.orthonormal
        have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        have h02 : ⟪e 0, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        have h10 : ⟪e 1, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        have h12 : ⟪e 1, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        have h20 : ⟪e 2, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
        ext <;> simp [inner_add_left, real_inner_smul_left, h01, h02, h10, h12, h20, h21] }

/-- `frameGraphParam` agrees identically with `sheetGraphParam` for `frameEquiv`. -/
public theorem frameGraphParam_eq_sheetGraphParam
    (e : OrthonormalBasis (Fin 3) ℝ E) (u : Plane → ℝ) (y : Plane) :
    frameGraphParam e u y = sheetGraphParam (frameEquiv e) u y := rfl

omit [FiniteDimensional ℝ E] in
/-- Coordinate reconstruction in an orthonormal 3-frame `e`. -/
public theorem frameGraphParam_reconstruct
    (e : OrthonormalBasis (Fin 3) ℝ E) (z : E) :
    (frameCoord e z).1 • e 0 + (frameCoord e z).2 • e 1 + ⟪z, e 2⟫_ℝ • e 2 = z := by
  have h := e.sum_repr' z
  rw [Fin.sum_univ_three] at h
  simpa only [frameCoord, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
    real_inner_comm (e _)] using h

omit [FiniteDimensional ℝ E] in
/-- Shifting a graph centered at an arbitrary basepoint `p₀` into ambient-origin
orthonormal coordinates. -/
public theorem frameGraphParam_translate
    (e : OrthonormalBasis (Fin 3) ℝ E) (p₀ : E) (w : Plane → ℝ) (y : Plane) :
    let c : Plane := (⟪p₀, e 0⟫_ℝ, ⟪p₀, e 1⟫_ℝ)
    let c₂ : ℝ := ⟪p₀, e 2⟫_ℝ
    p₀ + frameGraphParam e w y =
      frameGraphParam e (fun y' ↦ w (y' - c) + c₂) (y + c) := by
  intro c c₂
  have hp₀ : c.1 • e 0 + c.2 • e 1 + c₂ • e 2 = p₀ := by
    simpa only [c, c₂, frameCoord, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
      real_inner_comm (e _)] using frameGraphParam_reconstruct e p₀
  calc
    p₀ + frameGraphParam e w y
      = (c.1 • e 0 + c.2 • e 1 + c₂ • e 2) + (y.1 • e 0 + y.2 • e 1 + w y • e 2) := by
          rw [hp₀, frameGraphParam]
    _ = (y.1 + c.1) • e 0 + (y.2 + c.2) • e 1 + (w y + c₂) • e 2 := by
          module
    _ = frameGraphParam e (fun y' ↦ w (y' - c) + c₂) (y + c) := by
          simp [frameGraphParam, add_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
/-- `frameGraphParam` is smooth whenever `u` is smooth. -/
public theorem contDiffOn_frameGraphParam {k : WithTop ℕ∞}
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {Ω : Set Plane}
    (hu : ContDiffOn ℝ k u Ω) :
    ContDiffOn ℝ k (frameGraphParam e u) Ω :=
  ((contDiffOn_fst.smul contDiffOn_const).add (contDiffOn_snd.smul contDiffOn_const)).add
    (hu.smul contDiffOn_const)

/-! ### Reparametrization invariance of `chartShrinkerResidual` -/

/-- `chartNormalPosition` is invariant under a `C¹` local diffeomorphism of `ℝ × ℝ`. -/
public theorem chartNormalPosition_comp
    {F : Plane → E} {φ : Plane → Plane} {x : Plane} {y : E}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ F (φ x))
    (hBij : Bijective (fderiv ℝ φ x)) :
    chartNormalPosition (F ∘ φ) frame y x = chartNormalPosition F frame y (φ x) := by
  have hcomp : fderiv ℝ (F ∘ φ) x = (fderiv ℝ F (φ x)).comp (fderiv ℝ φ x) :=
    fderiv_comp x hF hφ
  have hrange : LinearMap.range (fderiv ℝ (F ∘ φ) x).toLinearMap =
      LinearMap.range (fderiv ℝ F (φ x)).toLinearMap := by
    rw [hcomp]
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fderiv ℝ φ x v, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hBij.2 u
      exact ⟨v, by simp [hv]⟩
  have hspan :
      Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ (F ∘ φ) x (frame i)) =
        Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ F (φ x) (frame i)) := by
    rw [span_frame_eq_range (F ∘ φ) x, span_frame_eq_range F (φ x), hrange]
  exact starProjection_orth_congr hspan (F (φ x) - y)

/-- `chartShrinkerResidual` is invariant under a `C²` local diffeomorphism of `ℝ × ℝ`. -/
public theorem chartShrinkerResidual_comp
    (τ : ℝ) {F : Plane → E} {φ : Plane → Plane} {x : Plane} {y : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hBij : Bijective (fderiv ℝ φ x)) (hImm : Injective (fderiv ℝ F (φ x))) :
    chartShrinkerResidual τ (F ∘ φ) frame y x = chartShrinkerResidual τ F frame y (φ x) := by
  have hb : (stdPlaneBasis : Fin 2 → Plane) = frame := funext stdPlaneBasis_apply
  unfold chartShrinkerResidual
  rw [chartNormalPosition_comp (hφ.differentiableAt (by norm_num))
        (hF.differentiableAt (by norm_num)) hBij]
  have hmc := chartMeanCurvatureVector_comp_basis hφ hF hBij hImm stdPlaneBasis stdPlaneBasis
  rw [hb] at hmc
  rw [hmc]

/-! ### Exact equivalence between vector shrinker residual and classical PDE -/

omit [FiniteDimensional ℝ E] in
private theorem frameGraphParam_fderiv
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (v : Plane) :
    fderiv ℝ (frameGraphParam e u) x v = v.1 • e 0 + v.2 • e 1 + fderiv ℝ u x v • e 2 := by
  have h1 : HasFDerivAt (fun y : Plane ↦ y.1 • e 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0)) x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const (e 0)
  have h2 : HasFDerivAt (fun y : Plane ↦ y.2 • e 1)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 1)) x :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const (e 1)
  have h3 : HasFDerivAt (fun y : Plane ↦ u y • e 2)
      ((fderiv ℝ u x).smulRight (e 2)) x :=
    hu.hasFDerivAt.smul_const (e 2)
  exact DFunLike.congr_fun ((h1.add h2).add h3).fderiv v

omit [FiniteDimensional ℝ E] in
private theorem frameGraphParam_linearIndependent
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) :
    LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (frameGraphParam e u) x (frame i)) := by
  have ho := e.orthonormal
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h20 : ⟪e 2, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • fderiv ℝ (frameGraphParam e u) x e₁ +
      g 1 • fderiv ℝ (frameGraphParam e u) x e₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  rw [frameGraphParam_fderiv e hu e₁, frameGraphParam_fderiv e hu e₂] at hg'
  have h0 := congrArg (fun z ↦ ⟪z, e 0⟫_ℝ) hg'
  have h1 := congrArg (fun z ↦ ⟪z, e 1⟫_ℝ) hg'
  simp [inner_add_left, real_inner_smul_left, h01, h10, h20, h21] at h0 h1
  intro i
  fin_cases i
  · exact h0
  · exact h1

omit [FiniteDimensional ℝ E] in
private theorem frameGraphParam_hessian
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) (a b : Plane) :
    fderiv ℝ (fderiv ℝ (frameGraphParam e u)) x a b =
      fderiv ℝ (fderiv ℝ u) x a b • e 2 := by
  have hev : (fun y : Plane ↦ fderiv ℝ (frameGraphParam e u) y b) =ᶠ[𝓝 x]
      fun y ↦ b.1 • e 0 + b.2 • e 1 + fderiv ℝ u y b • e 2 := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact frameGraphParam_fderiv e (hy.differentiableAt (by norm_num)) b
  have hDG : DifferentiableAt ℝ (fderiv ℝ (frameGraphParam e u)) x := by
    have hG : ContDiffAt ℝ 2 (frameGraphParam e u) x :=
      ((contDiffAt_fst.smul contDiffAt_const).add (contDiffAt_snd.smul contDiffAt_const)).add
        (hu.smul contDiffAt_const)
    exact (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : HasFDerivAt (fun y : Plane ↦ fderiv ℝ (frameGraphParam e u) y b)
      ((fderiv ℝ (fderiv ℝ (frameGraphParam e u)) x).flip b) x := by
    have h := hDG.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h
  have hR : HasFDerivAt (fun y : Plane ↦ b.1 • e 0 + b.2 • e 1 + fderiv ℝ u y b • e 2)
      (((fderiv ℝ (fderiv ℝ u) x).flip b).smulRight (e 2)) x := by
    have h0 := (hDu.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).smul_const (e 2)
    have h1 := h0.const_add (b.1 • e 0 + b.2 • e 1)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h1
  have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  exact DFunLike.congr_fun heq a

/-- Exact equivalence between the vector shrinker equation
`chartShrinkerResidual 1 (frameGraphParam e u) frame 0 x = 0` and the scalar
non-parametric shrinker PDE appearing in `IsClassicalShrinkerGraphOn`. -/
public theorem chartShrinkerResidual_frameGraphParam_eq_zero_iff
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {x : Plane}
    (hu : ContDiffAt ℝ 2 u x) :
    chartShrinkerResidual 1 (frameGraphParam e u) frame 0 x = 0 ↔
      let q : Plane := (-(fderiv ℝ u x e₂), fderiv ℝ u x e₁)
      fderiv ℝ (fderiv ℝ u) x e₁ e₁ + fderiv ℝ (fderiv ℝ u) x e₂ e₂ +
        fderiv ℝ (fderiv ℝ u) x q q +
        (1 + (q.1 ^ 2 + q.2 ^ 2)) * (u x - fderiv ℝ u x x) / 2 = 0 := by
  have ho := e.orthonormal
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h02 : ⟪e 0, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h20 : ⟪e 2, e 0⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  have h21 : ⟪e 2, e 1⟫_ℝ = 0 := by simp [orthonormal_iff_ite.mp ho]
  set G := frameGraphParam e u
  set u₁ := fderiv ℝ u x e₁
  set u₂ := fderiv ℝ u x e₂
  set A := fderiv ℝ (fderiv ℝ u) x
  set q : Plane := (-u₂, u₁)
  set W : ℝ := 1 + (u₁ ^ 2 + u₂ ^ 2)
  have hW : 0 < W := by dsimp [W]; positivity
  have hdu : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hImm : LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ G x (frame i)) :=
    frameGraphParam_linearIndependent e hdu
  let T : Submodule ℝ E := Submodule.span ℝ (range fun i : Fin 2 ↦ fderiv ℝ G x (frame i))
  let ν : E := (-u₁) • e 0 + (-u₂) • e 1 + e 2
  have hν_orth : ν ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hker : range (fun i : Fin 2 ↦ fderiv ℝ G x (frame i)) ⊆
        LinearMap.ker (innerSL ℝ ν).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      change ⟪ν, fderiv ℝ G x (frame i)⟫_ℝ = 0
      fin_cases i
      · simp [ν, G, frameGraphParam_fderiv e hdu e₁, u₁,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h02, h10, h12, h20]
      · simp [ν, G, frameGraphParam_fderiv e hdu e₂, u₂,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h01, h02, h12, h21]
    exact (Submodule.span_le.mpr hker) hw
  have hν_ne : ν ≠ 0 := by
    intro h
    have h2 := congrArg (fun z ↦ ⟪z, e 2⟫_ℝ) h
    simp [ν, inner_add_left, real_inner_smul_left, h02, h12] at h2
  have hdimE : Module.finrank ℝ E = 3 := by
    simpa using Module.finrank_eq_card_basis e.toBasis
  have hdimT : Module.finrank ℝ T = 2 := by
    simpa [T] using finrank_span_eq_card hImm
  have hdimOrth : Module.finrank ℝ Tᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal T
    omega
  have hspanOrth : Tᗮ = Submodule.span ℝ {ν} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hν_orth)
    · rw [finrank_span_singleton hν_ne, hdimOrth]
  have hGram : Matrix.gram ℝ (fun i : Fin 2 ↦ fderiv ℝ G x (frame i)) =
      !![1 + u₁ ^ 2, u₁ * u₂; u₁ * u₂, 1 + u₂ ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change ⟪fderiv ℝ (frameGraphParam e u) x (1, 0), fderiv ℝ (frameGraphParam e u) x (1, 0)⟫_ℝ = 1 + u₁ ^ 2
      rw [frameGraphParam_fderiv e hdu (1, 0)]
      simp only [one_smul, zero_smul, add_zero, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h02, h20,
        real_inner_self_eq_norm_sq, e.orthonormal.1, norm_smul, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    · change ⟪fderiv ℝ (frameGraphParam e u) x (1, 0), fderiv ℝ (frameGraphParam e u) x (0, 1)⟫_ℝ = u₁ * u₂
      rw [frameGraphParam_fderiv e hdu (1, 0), frameGraphParam_fderiv e hdu (0, 1)]
      simp only [one_smul, zero_smul, add_zero, zero_add, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h01, h02, h21,
        real_inner_self_eq_norm_sq, e.orthonormal.1]
      ring
    · change ⟪fderiv ℝ (frameGraphParam e u) x (0, 1), fderiv ℝ (frameGraphParam e u) x (1, 0)⟫_ℝ = u₁ * u₂
      rw [frameGraphParam_fderiv e hdu (0, 1), frameGraphParam_fderiv e hdu (1, 0)]
      simp only [one_smul, zero_smul, add_zero, zero_add, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h10, h12, h20,
        real_inner_self_eq_norm_sq, e.orthonormal.1]
      ring
    · change ⟪fderiv ℝ (frameGraphParam e u) x (0, 1), fderiv ℝ (frameGraphParam e u) x (0, 1)⟫_ℝ = 1 + u₂ ^ 2
      rw [frameGraphParam_fderiv e hdu (0, 1)]
      simp only [one_smul, zero_smul, zero_add, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h12, h21,
        real_inner_self_eq_norm_sq, e.orthonormal.1, norm_smul, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
  have hGramInv : (Matrix.gram ℝ (fun i : Fin 2 ↦ fderiv ℝ G x (frame i)))⁻¹ =
      W⁻¹ • !![1 + u₂ ^ 2, -(u₁ * u₂); -(u₁ * u₂), 1 + u₁ ^ 2] := by
    rw [hGram]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, W] <;>
      field_simp [hW.ne'] <;> ring
  have hν_e2 : ⟪ν, e 2⟫_ℝ = 1 := by
    simp [ν, inner_add_left, real_inner_smul_left, h02, h12]
  have hmc_inner : ⟪ν, chartMeanCurvatureVector G frame x⟫_ℝ =
      W⁻¹ * (A e₁ e₁ + A e₂ e₂ + A q q) := by
    rw [chartMeanCurvatureVector_inner_orth hν_orth, hGramInv]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hq_exp : q = (-u₂) • e₁ + u₁ • e₂ := by ext <;> simp [q]
    have hAq : A q q = u₂ ^ 2 * A e₁ e₁ - u₁ * u₂ * A e₁ e₂ - u₁ * u₂ * A e₂ e₁ +
        u₁ ^ 2 * A e₂ e₂ := by
      conv_lhs => rw [hq_exp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    have hH : ∀ v w : Plane, ⟪ν, fderiv ℝ (fderiv ℝ G) x v w⟫_ℝ = A v w := fun v w ↦ by
      rw [show G = frameGraphParam e u from rfl, frameGraphParam_hessian e hu v w,
        real_inner_smul_right, hν_e2, mul_one]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, hH]
    rw [hAq]
    change W⁻¹ * (1 + u₂ ^ 2) * A e₁ e₁ + W⁻¹ * -(u₁ * u₂) * A e₁ e₂ +
      (W⁻¹ * -(u₁ * u₂) * A e₂ e₁ + W⁻¹ * (1 + u₁ ^ 2) * A e₂ e₂) =
      W⁻¹ * (A e₁ e₁ + A e₂ e₂ +
        (u₂ ^ 2 * A e₁ e₁ - u₁ * u₂ * A e₁ e₂ - u₁ * u₂ * A e₂ e₁ + u₁ ^ 2 * A e₂ e₂))
    ring
  have hpos_inner : ⟪ν, chartNormalPosition G frame 0 x⟫_ℝ = u x - fderiv ℝ u x x := by
    rw [chartNormalPosition_inner_orth hν_orth, sub_zero]
    have hx_exp : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp
    have hux : fderiv ℝ u x x = x.1 * u₁ + x.2 * u₂ := by
      calc fderiv ℝ u x x
          = fderiv ℝ u x (x.1 • e₁ + x.2 • e₂) := congrArg (fderiv ℝ u x) hx_exp
        _ = x.1 * u₁ + x.2 * u₂ := by simp only [map_add, map_smul, smul_eq_mul, u₁, u₂]
    rw [hux]
    simp [ν, G, frameGraphParam, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h01, h02, h10, h12, h20, h21]
    ring
  have hres_mem : chartShrinkerResidual 1 G frame 0 x ∈ Tᗮ := by
    unfold chartShrinkerResidual chartMeanCurvatureVector chartNormalPosition
    exact Tᗮ.add_mem (Submodule.coe_mem _) (Tᗮ.smul_mem _ (Submodule.coe_mem _))
  have hres_zero_iff : chartShrinkerResidual 1 G frame 0 x = 0 ↔
      ⟪ν, chartShrinkerResidual 1 G frame 0 x⟫_ℝ = 0 := by
    constructor
    · intro h; simp [h]
    · intro h
      rw [hspanOrth, Submodule.mem_span_singleton] at hres_mem
      obtain ⟨c, hc⟩ := hres_mem
      rw [← hc, real_inner_smul_right] at h
      have hνpos : 0 < ⟪ν, ν⟫_ℝ := real_inner_self_pos.mpr hν_ne
      have hc0 : c = 0 := (mul_eq_zero.mp h).resolve_right hνpos.ne'
      rw [← hc, hc0, zero_smul]
  rw [hres_zero_iff, chartShrinkerResidual, inner_add_right, real_inner_smul_right,
    hmc_inner, hpos_inner, mul_one]
  have hqsq : q.1 ^ 2 + q.2 ^ 2 = u₁ ^ 2 + u₂ ^ 2 := by dsimp [q]; ring
  change W⁻¹ * (A e₁ e₁ + A e₂ e₂ + A q q) + (2 : ℝ)⁻¹ * (u x - fderiv ℝ u x x) = 0 ↔
    A e₁ e₁ + A e₂ e₂ + A q q + (1 + (q.1 ^ 2 + q.2 ^ 2)) * (u x - fderiv ℝ u x x) / 2 = 0
  rw [hqsq]
  change _ ↔ A e₁ e₁ + A e₂ e₂ + A q q + W * (u x - fderiv ℝ u x x) / 2 = 0
  have hWne : W ≠ 0 := hW.ne'
  constructor <;> intro h
  · have h' := congrArg (W * ·) h
    field_simp [hWne] at h' ⊢
    linarith only [h']
  · have h' := congrArg (W⁻¹ * ·) h
    field_simp [hWne] at h' ⊢
    linarith only [h']

/-- A `C²` orthonormal-frame graph satisfying `chartShrinkerResidual 1 = 0` on
an open set `Ω` satisfies `IsClassicalShrinkerGraphOn u Ω`. -/
public theorem isClassicalShrinkerGraphOn_of_chartShrinkerResidual
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {Ω : Set Plane}
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hres : ∀ x ∈ Ω, chartShrinkerResidual 1 (frameGraphParam e u) frame 0 x = 0) :
    IsClassicalShrinkerGraphOn u Ω :=
  ⟨hu, fun x hx ↦
    (chartShrinkerResidual_frameGraphParam_eq_zero_iff e (hu.contDiffAt (ho.mem_nhds hx))).mp
      (hres x hx)⟩

/-- If an orthonormal-frame graph `frameGraphParam e u` is a `C²` local
diffeomorphic reparametrization of a shrinker chart `G` satisfying
`chartShrinkerResidual 1 G frame 0 = 0`, then `IsClassicalShrinkerGraphOn u Ω`. -/
public theorem isClassicalShrinkerGraphOn_of_reparam
    (e : OrthonormalBasis (Fin 3) ℝ E) {u : Plane → ℝ} {Ω V : Set Plane}
    {G : Plane → E} {φ : Plane → Plane}
    (ho : IsOpen Ω) (hVo : IsOpen V) (hu : ContDiffOn ℝ 2 u Ω)
    (hG : ContDiffOn ℝ 2 G V) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hmaps : MapsTo φ Ω V)
    (hBij : ∀ x ∈ Ω, Bijective (fderiv ℝ φ x))
    (hImm : ∀ x ∈ Ω, Injective (fderiv ℝ G (φ x)))
    (heq : ∀ x ∈ Ω, frameGraphParam e u x = G (φ x))
    (hres : ∀ z ∈ V, chartShrinkerResidual 1 G frame 0 z = 0) :
    IsClassicalShrinkerGraphOn u Ω := by
  refine isClassicalShrinkerGraphOn_of_chartShrinkerResidual e ho hu fun x hx ↦ ?_
  have hEv : frameGraphParam e u =ᶠ[𝓝 x] G ∘ φ :=
    Filter.Eventually.mono (ho.mem_nhds hx) fun y hy ↦ heq y hy
  have hCon : chartShrinkerResidual 1 (frameGraphParam e u) frame 0 x =
      chartShrinkerResidual 1 (G ∘ φ) frame 0 x := by
    unfold chartShrinkerResidual
    rw [chartMeanCurvatureVector_congr_of_eventuallyEq hEv frame,
      chartNormalPosition_congr hEv.eq_of_nhds hEv.fderiv_eq]
  rw [hCon, chartShrinkerResidual_comp 1 (hφ.contDiffAt (ho.mem_nhds hx))
    (hG.contDiffAt (hVo.mem_nhds (hmaps hx))) (hBij x hx) (hImm x hx)]
  exact hres (φ x) (hmaps hx)

/-! ### Part (B): Common-frame reparametrization and ordered sheet coincidence -/

/-- Inverse Function Theorem reparametrization of a smooth shrinker chart into
an orthonormal frame `e` adapted to its tangent plane at `G a = p`. -/
public theorem exists_classicalShrinkerGraph_of_smooth_chart
    (e : OrthonormalBasis (Fin 3) ℝ E) {V : Set Plane} {G : Plane → E} {a : Plane} {p : E}
    (hVo : IsOpen V) (ha : a ∈ V) (hGa : G a = p)
    (hG : ContDiffOn ℝ ∞ G V)
    (hImm : Injective (fderiv ℝ G a))
    (hTan : ∀ v : Plane, ⟪fderiv ℝ G a v, e 2⟫_ℝ = 0)
    (hres : ∀ z ∈ V, chartShrinkerResidual 1 G frame 0 z = 0) :
    ∃ (Ω : Set Plane) (φ : Plane → Plane) (u : Plane → ℝ),
      IsOpen Ω ∧ frameCoord e p ∈ Ω ∧
      φ (frameCoord e p) = a ∧ MapsTo φ Ω V ∧
      ContDiffOn ℝ ∞ φ Ω ∧ ContDiffOn ℝ ∞ u Ω ∧
      (∀ y ∈ Ω, frameCoord e (G (φ y)) = y) ∧
      (∀ y ∈ Ω, frameGraphParam e u y = G (φ y)) ∧
      u (frameCoord e p) = ⟪p, e 2⟫_ℝ ∧
      fderiv ℝ u (frameCoord e p) = 0 ∧
      IsClassicalShrinkerGraphOn u Ω := by
  let ψ : Plane → Plane := fun z ↦ frameCoord e (G z)
  have hψ_smooth : ContDiffAt ℝ ∞ ψ a :=
    (frameCoord e).contDiff.contDiffAt.comp a (hG.contDiffAt (hVo.mem_nhds ha))
  have hψ_fderiv : HasFDerivAt ψ ((frameCoord e).comp (fderiv ℝ G a)) a :=
    (frameCoord e).hasFDerivAt.comp a
      ((hG.contDiffAt (hVo.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hLin_inj : Injective ((frameCoord e).comp (fderiv ℝ G a)) := by
    intro v₁ v₂ h
    have h0 : frameCoord e (fderiv ℝ G a (v₁ - v₂)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr h
    have h1 : (frameCoord e (fderiv ℝ G a (v₁ - v₂))).1 = 0 := congrArg Prod.fst h0
    have h2 : (frameCoord e (fderiv ℝ G a (v₁ - v₂))).2 = 0 := congrArg Prod.snd h0
    have h3 : ⟪fderiv ℝ G a (v₁ - v₂), e 2⟫_ℝ = 0 := hTan (v₁ - v₂)
    have hrec := frameGraphParam_reconstruct e (fderiv ℝ G a (v₁ - v₂))
    rw [h1, h2, h3] at hrec
    simp only [zero_smul, add_zero] at hrec
    have hz : fderiv ℝ G a (v₁ - v₂) = fderiv ℝ G a 0 := by
      rw [map_zero]
      exact hrec.symm
    exact sub_eq_zero.mp (hImm hz)
  let L : Plane ≃L[ℝ] Plane :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective ((frameCoord e).comp (fderiv ℝ G a)).toLinearMap
        ⟨hLin_inj, LinearMap.injective_iff_surjective.mp hLin_inj⟩)
  have hStrict : HasStrictFDerivAt ψ (L : Plane →L[ℝ] Plane) a :=
    hψ_smooth.hasStrictFDerivAt hψ_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let H := hStrict.toOpenPartialHomeomorph ψ
  have hH_coe : (H : Plane → Plane) = ψ := hStrict.toOpenPartialHomeomorph_coe
  have ha_src : a ∈ H.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hpa_tgt : frameCoord e p ∈ H.target := by
    have : ψ a ∈ H.target := H.map_source ha_src
    simpa [ψ, hGa] using this
  let φ : Plane → Plane := H.symm
  have hφ_mem : φ (frameCoord e p) = a := by
    have : H.symm (H a) = a := H.left_inv ha_src
    simpa [φ, hH_coe, ψ, hGa] using this
  have hφ_cont : ContinuousOn φ H.target := H.continuousOn_invFun
  have hφ_tend : Tendsto φ (𝓝 (frameCoord e p)) (𝓝 a) := by
    rw [← hφ_mem]
    exact (hφ_cont.continuousAt (H.open_target.mem_nhds hpa_tgt)).tendsto
  let det2 : (Plane →L[ℝ] Plane) → ℝ := fun f ↦
    (f (1, 0)).1 * (f (0, 1)).2 - (f (1, 0)).2 * (f (0, 1)).1
  have hdet_ne : det2 (fderiv ℝ ψ a) ≠ 0 := by
    intro h0
    have h0' : det2 (L : Plane →L[ℝ] Plane) = 0 := by
      have hL : (L : Plane →L[ℝ] Plane) = (frameCoord e).comp (fderiv ℝ G a) := rfl
      rw [hL, ← hψ_fderiv.fderiv]
      exact h0
    set a11 := (L (1, 0)).1
    set a21 := (L (1, 0)).2
    set a12 := (L (0, 1)).1
    set a22 := (L (0, 1)).2
    have hlin : a11 * a22 - a21 * a12 = 0 := h0'
    have hbij : ∀ v : Plane, L v = (v.1 * a11 + v.2 * a12, v.1 * a21 + v.2 * a22) := fun v ↦ by
      have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
      calc L v = L (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg L hv
        _ = v.1 • L (1, 0) + v.2 • L (0, 1) := by rw [map_add, map_smul, map_smul]
        _ = (v.1 * a11 + v.2 * a12, v.1 * a21 + v.2 * a22) := rfl
    by_cases h1 : a11 = 0 ∧ a21 = 0
    · have : L (1, 0) = L (0, 0) := by
        rw [hbij (1, 0), hbij (0, 0)]; simp [h1.1, h1.2]
      have := L.injective this
      simp at this
    · have hv0 : L (a12, -a11) = L (0, 0) ∨ L (a22, -a21) = L (0, 0) := by
        left; rw [hbij, hbij]; ext <;> simp <;> linarith
      rcases hv0 with hl | hr
      · have hzero := L.injective hl
        have ha12 : a12 = 0 := by simpa using congrArg Prod.fst hzero
        have ha11 : a11 = 0 := by simpa using congrArg Prod.snd hzero
        have ha21 : a21 ≠ 0 := fun h ↦ h1 ⟨ha11, h⟩
        have hzero2 : L (a22, -a21) = L (0, 0) := by
          rw [hbij, hbij]; ext <;> simp [ha11, ha12] ; ring
        have := congrArg Prod.snd (L.injective hzero2)
        exact ha21 (by simpa using this)
      · have hzero := L.injective hr
        have ha22 : a22 = 0 := by simpa using congrArg Prod.fst hzero
        have ha21 : a21 = 0 := by simpa using congrArg Prod.snd hzero
        have ha11 : a11 ≠ 0 := fun h ↦ h1 ⟨h, ha21⟩
        have hzero2 : L (a12, -a11) = L (0, 0) := by
          rw [hbij, hbij]; ext <;> simp [ha21, ha22] ; ring
        have := congrArg Prod.snd (L.injective hzero2)
        exact ha11 (by simpa using this)
  have hfderiv_cont : ContinuousAt (fun z : Plane ↦ fderiv ℝ ψ z) a :=
    (hψ_smooth.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
  have hdet2_cont : Continuous det2 := by
    have hev : ∀ v : Plane, Continuous (fun f : Plane →L[ℝ] Plane ↦ f v) :=
      fun v ↦ (ContinuousLinearMap.apply ℝ Plane v).continuous
    exact ((continuous_fst.comp (hev (1, 0))).mul (continuous_snd.comp (hev (0, 1)))).sub
      ((continuous_snd.comp (hev (1, 0))).mul (continuous_fst.comp (hev (0, 1))))
  have hdet_ev : ∀ᶠ z in 𝓝 a, det2 (fderiv ℝ ψ z) ≠ 0 :=
    (hdet2_cont.continuousAt.comp hfderiv_cont).eventually_ne hdet_ne
  have hGood0 : ∀ᶠ y in 𝓝 (frameCoord e p),
      y ∈ H.target ∧ φ y ∈ V ∧ det2 (fderiv ℝ ψ (φ y)) ≠ 0 :=
    Filter.Eventually.and (H.open_target.mem_nhds hpa_tgt)
      ((hφ_tend.eventually (hVo.mem_nhds ha)).and (hφ_tend.eventually hdet_ev))
  obtain ⟨Ω, hΩ_sub, hΩ_open, hΩ_mem⟩ := _root_.mem_nhds_iff.mp hGood0
  have hφ_smooth_at : ∀ y ∈ Ω, ContDiffAt ℝ ∞ φ y := by
    intro y hy
    have hytgt : y ∈ H.target := (hΩ_sub hy).1
    have hφV : φ y ∈ V := (hΩ_sub hy).2.1
    have hdet_y : det2 (fderiv ℝ ψ (φ y)) ≠ 0 := (hΩ_sub hy).2.2
    have hψ_sm_y : ContDiffAt ℝ ∞ ψ (φ y) :=
      ((frameCoord e).contDiff.contDiffAt).comp (φ y) (hG.contDiffAt (hVo.mem_nhds hφV))
    have hψ_diff_y : DifferentiableAt ℝ ψ (φ y) := hψ_sm_y.differentiableAt (by simp)
    have hInj_y : Injective (fderiv ℝ ψ (φ y)).toLinearMap := by
      intro v₁ v₂ hv
      have h0 : fderiv ℝ ψ (φ y) (v₁ - v₂) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hv
      set w := v₁ - v₂
      have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
      have hlin : fderiv ℝ ψ (φ y) w =
          (w.1 * (fderiv ℝ ψ (φ y) (1, 0)).1 + w.2 * (fderiv ℝ ψ (φ y) (0, 1)).1,
           w.1 * (fderiv ℝ ψ (φ y) (1, 0)).2 + w.2 * (fderiv ℝ ψ (φ y) (0, 1)).2) := by
        calc fderiv ℝ ψ (φ y) w
            = fderiv ℝ ψ (φ y) (w.1 • (1, 0) + w.2 • (0, 1)) := congrArg _ hw
          _ = w.1 • fderiv ℝ ψ (φ y) (1, 0) + w.2 • fderiv ℝ ψ (φ y) (0, 1) := by
                rw [map_add, map_smul, map_smul]
          _ = _ := rfl
      rw [hlin] at h0
      have h1 : w.1 * (fderiv ℝ ψ (φ y) (1, 0)).1 + w.2 * (fderiv ℝ ψ (φ y) (0, 1)).1 = 0 :=
        congrArg Prod.fst h0
      have h2 : w.1 * (fderiv ℝ ψ (φ y) (1, 0)).2 + w.2 * (fderiv ℝ ψ (φ y) (0, 1)).2 = 0 :=
        congrArg Prod.snd h0
      have hw1 : w.1 = 0 := by
        have : w.1 * det2 (fderiv ℝ ψ (φ y)) = 0 := by
          dsimp [det2]; linarith [
            congrArg (· * (fderiv ℝ ψ (φ y) (0, 1)).2) h1,
            congrArg (· * (fderiv ℝ ψ (φ y) (0, 1)).1) h2]
        exact (mul_eq_zero.mp this).resolve_right hdet_y
      have hw2 : w.2 = 0 := by
        have : w.2 * det2 (fderiv ℝ ψ (φ y)) = 0 := by
          dsimp [det2]; linarith [
            congrArg (· * (fderiv ℝ ψ (φ y) (1, 0)).1) h2,
            congrArg (· * (fderiv ℝ ψ (φ y) (1, 0)).2) h1]
        exact (mul_eq_zero.mp this).resolve_right hdet_y
      exact sub_eq_zero.mp (by ext <;> [exact hw1; exact hw2])
    let Ly : Plane ≃L[ℝ] Plane :=
      LinearEquiv.toContinuousLinearEquiv
        (LinearEquiv.ofBijective (fderiv ℝ ψ (φ y)).toLinearMap
          ⟨hInj_y, LinearMap.injective_iff_surjective.mp hInj_y⟩)
    have hfd_y : HasFDerivAt ψ (Ly : Plane →L[ℝ] Plane) (φ y) := by
      change HasFDerivAt ψ (fderiv ℝ ψ (φ y)) (φ y)
      exact hψ_diff_y.hasFDerivAt
    let g : Plane → Plane := hψ_sm_y.localInverse hfd_y (by simp)
    have hS : ContDiffAt ℝ ∞ g (ψ (φ y)) := hψ_sm_y.to_localInverse hfd_y (by simp)
    have hψφy : ψ (φ y) = y := by simpa [φ, hH_coe] using H.right_inv hytgt
    have hS' : ContDiffAt ℝ ∞ g y := hψφy ▸ hS
    have hLoc : φ =ᶠ[𝓝 y] g := by
      have hsrc : φ y ∈ H.source := H.map_target hytgt
      have hcont_inv : ContinuousAt g y := hS'.continuousAt
      have hev_src : ∀ᶠ w in 𝓝 y, g w ∈ H.source := by
        apply hcont_inv.tendsto.eventually
        have hself : g y = φ y := by
          have := hψ_sm_y.localInverse_apply_image hfd_y (by simp)
          simpa only [g, hψφy] using this
        rw [hself]
        exact H.open_source.mem_nhds hsrc
      have hright : ∀ᶠ w in 𝓝 y, ψ (g w) = w := by
        have hst := hψ_sm_y.hasStrictFDerivAt hfd_y (by simp)
        have := hst.eventually_right_inverse
        simpa only [g, hψφy, ContDiffAt.localInverse] using this
      filter_upwards [hev_src, hright] with w hw_src hw_right
      have := H.left_inv hw_src
      simpa [φ, hH_coe, hw_right] using this
    exact hS'.congr_of_eventuallyEq hLoc
  let u : Plane → ℝ := fun y ↦ ⟪G (φ y), e 2⟫_ℝ
  have hφ_smooth : ContDiffOn ℝ ∞ φ Ω :=
    fun y hy ↦ (hφ_smooth_at y hy).contDiffWithinAt
  have hmaps : MapsTo φ Ω V := fun y hy ↦ (hΩ_sub hy).2.1
  have hu_smooth : ContDiffOn ℝ ∞ u Ω :=
    (hG.comp hφ_smooth hmaps).inner ℝ contDiffOn_const
  have hcoord : ∀ y ∈ Ω, frameCoord e (G (φ y)) = y := by
    intro y hy
    have h := H.right_inv (hΩ_sub hy).1
    simpa [φ, hH_coe, ψ] using h
  have hgraph : ∀ y ∈ Ω, frameGraphParam e u y = G (φ y) := by
    intro y hy
    have hrec := frameGraphParam_reconstruct e (G (φ y))
    rw [hcoord y hy] at hrec
    simpa [frameGraphParam, u] using hrec
  have hBij : ∀ y ∈ Ω, Bijective (fderiv ℝ φ y) := by
    intro y hy
    have hdφ : DifferentiableAt ℝ φ y := (hφ_smooth_at y hy).differentiableAt (by simp)
    have hdψ : DifferentiableAt ℝ ψ (φ y) :=
      (frameCoord e).differentiableAt.comp (φ y)
        ((hG.contDiffAt (hVo.mem_nhds (hmaps hy))).differentiableAt (by simp))
    have hEq : ψ ∘ φ =ᶠ[𝓝 y] id :=
      Filter.Eventually.mono (hΩ_open.mem_nhds hy) fun z hz ↦ hcoord z hz
    have hcomp : (fderiv ℝ ψ (φ y)).comp (fderiv ℝ φ y) = ContinuousLinearMap.id ℝ Plane := by
      have h := (hdψ.hasFDerivAt.comp y hdφ.hasFDerivAt).congr_of_eventuallyEq hEq.symm
      exact h.unique (hasFDerivAt_id y)
    have hinj : Injective (fderiv ℝ φ y) :=
      (show LeftInverse (fderiv ℝ ψ (φ y)) (fderiv ℝ φ y) from
        fun v ↦ DFunLike.congr_fun hcomp v).injective
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hImmΩ : ∀ y ∈ Ω, Injective (fderiv ℝ G (φ y)) := by
    intro y hy
    have hsrc : φ y ∈ H.source := H.map_target (hΩ_sub hy).1
    have hdψ : DifferentiableAt ℝ ψ (φ y) :=
      (frameCoord e).differentiableAt.comp (φ y)
        ((hG.contDiffAt (hVo.mem_nhds (hmaps hy))).differentiableAt (by simp))
    have hdφ : DifferentiableAt ℝ φ y := (hφ_smooth_at y hy).differentiableAt (by simp)
    have hψ_at : ψ (φ y) = y := hcoord y hy
    have hEq : φ ∘ ψ =ᶠ[𝓝 (φ y)] id := by
      filter_upwards [H.open_source.mem_nhds hsrc] with z hz
      exact H.left_inv hz
    have hcomp : (fderiv ℝ φ (ψ (φ y))).comp (fderiv ℝ ψ (φ y)) =
        ContinuousLinearMap.id ℝ Plane := by
      have hdφ' : DifferentiableAt ℝ φ (ψ (φ y)) := hψ_at.symm ▸ hdφ
      have h := (hdφ'.hasFDerivAt.comp (φ y) hdψ.hasFDerivAt).congr_of_eventuallyEq hEq.symm
      exact h.unique (hasFDerivAt_id (φ y))
    have hψ_inj : Injective (fderiv ℝ ψ (φ y)) :=
      (show LeftInverse (fderiv ℝ φ (ψ (φ y))) (fderiv ℝ ψ (φ y)) from
        fun v ↦ DFunLike.congr_fun hcomp v).injective
    have hψ_eq : fderiv ℝ ψ (φ y) = (frameCoord e).comp (fderiv ℝ G (φ y)) :=
      ((frameCoord e).hasFDerivAt.comp (φ y)
        ((hG.contDiffAt (hVo.mem_nhds (hmaps hy))).differentiableAt (by simp)).hasFDerivAt).fderiv
    intro v₁ v₂ h
    apply hψ_inj
    rw [hψ_eq]
    simp [h]
  have hClass : IsClassicalShrinkerGraphOn u Ω :=
    isClassicalShrinkerGraphOn_of_reparam e hΩ_open hVo (hu_smooth.of_le (by simp))
      (hG.of_le (by simp)) (hφ_smooth.of_le (by simp)) hmaps hBij hImmΩ hgraph hres
  have hdu0 : fderiv ℝ u (frameCoord e p) = 0 := by
    have hdφ : DifferentiableAt ℝ φ (frameCoord e p) :=
      (hφ_smooth_at _ hΩ_mem).differentiableAt (by simp)
    have hdG : DifferentiableAt ℝ G (φ (frameCoord e p)) := by
      rw [hφ_mem]
      exact (hG.contDiffAt (hVo.mem_nhds ha)).differentiableAt (by simp)
    have hdu : HasFDerivAt u
        ((innerSL ℝ (e 2)).comp ((fderiv ℝ G (φ (frameCoord e p))).comp (fderiv ℝ φ (frameCoord e p))))
        (frameCoord e p) := by
      have h := (innerSL ℝ (e 2)).hasFDerivAt.comp (frameCoord e p)
        (hdG.hasFDerivAt.comp (frameCoord e p) hdφ.hasFDerivAt)
      have heq : (fun y : Plane ↦ ⟪G (φ y), e 2⟫_ℝ) = (innerSL ℝ (e 2)) ∘ G ∘ φ :=
        funext fun y ↦ (real_inner_comm (G (φ y)) (e 2)).symm
      change HasFDerivAt (fun y : Plane ↦ ⟪G (φ y), e 2⟫_ℝ) _ _
      rwa [heq]
    apply ContinuousLinearMap.ext
    intro v
    rw [hdu.fderiv]
    simp only [ContinuousLinearMap.comp_apply, zero_apply, innerSL_apply_apply, hφ_mem]
    rw [real_inner_comm]
    exact hTan _
  exact ⟨Ω, φ, u, hΩ_open, hΩ_mem, hφ_mem, hmaps, hφ_smooth, hu_smooth,
    hcoord, hgraph, by simp [u, hφ_mem, hGa], hdu0, hClass⟩

/-- Two smooth shrinker sheets meeting at `p` with the same tangent plane both
reparametrize as `C^∞` classical shrinker graphs over a common connected open
ball `Ω = Metric.ball (frameCoord e p) δ₀` in an adapted orthonormal frame `e`.
If they are locally ordered on `Ω`, they coincide throughout `Ω`. -/
public theorem exists_common_frame_ordered_coincidence
    (e : OrthonormalBasis (Fin 3) ℝ E)
    {V₁ V₂ : Set Plane} {G₁ G₂ : Plane → E} {a₁ a₂ : Plane} {p : E}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (ha₁ : a₁ ∈ V₁) (ha₂ : a₂ ∈ V₂)
    (hG₁a : G₁ a₁ = p) (hG₂a : G₂ a₂ = p)
    (hG₁ : ContDiffOn ℝ ∞ G₁ V₁) (hG₂ : ContDiffOn ℝ ∞ G₂ V₂)
    (hImm₁ : Injective (fderiv ℝ G₁ a₁)) (hImm₂ : Injective (fderiv ℝ G₂ a₂))
    (hTan₁ : ∀ v : Plane, ⟪fderiv ℝ G₁ a₁ v, e 2⟫_ℝ = 0)
    (hTan₂ : ∀ v : Plane, ⟪fderiv ℝ G₂ a₂ v, e 2⟫_ℝ = 0)
    (hres₁ : ∀ z ∈ V₁, chartShrinkerResidual 1 G₁ frame 0 z = 0)
    (hres₂ : ∀ z ∈ V₂, chartShrinkerResidual 1 G₂ frame 0 z = 0) :
    ∃ (δ₀ : ℝ) (φ₁ φ₂ : Plane → Plane) (u₁ u₂ : Plane → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ δ₀
      0 < δ₀ ∧
      φ₁ y₀ = a₁ ∧ φ₂ y₀ = a₂ ∧
      MapsTo φ₁ Ω V₁ ∧ MapsTo φ₂ Ω V₂ ∧
      ContDiffOn ℝ ∞ φ₁ Ω ∧ ContDiffOn ℝ ∞ φ₂ Ω ∧
      ContDiffOn ℝ ∞ u₁ Ω ∧ ContDiffOn ℝ ∞ u₂ Ω ∧
      (∀ y ∈ Ω, frameGraphParam e u₁ y = G₁ (φ₁ y)) ∧
      (∀ y ∈ Ω, frameGraphParam e u₂ y = G₂ (φ₂ y)) ∧
      u₁ y₀ = ⟪p, e 2⟫_ℝ ∧ u₂ y₀ = ⟪p, e 2⟫_ℝ ∧
      fderiv ℝ u₁ y₀ = 0 ∧ fderiv ℝ u₂ y₀ = 0 ∧
      IsClassicalShrinkerGraphOn u₁ Ω ∧ IsClassicalShrinkerGraphOn u₂ Ω ∧
      (((∀ y ∈ Ω, u₁ y ≤ u₂ y) ∨ (∀ y ∈ Ω, u₂ y ≤ u₁ y)) →
        EqOn u₁ u₂ Ω ∧ frameGraphParam e u₁ '' Ω = frameGraphParam e u₂ '' Ω) := by
  obtain ⟨Ω₁, φ₁, u₁, hΩ₁o, hΩ₁m, hφ₁0, hmaps₁, hφ₁s, hu₁s, _, hgr₁, hu₁0, hdu₁0, hC₁⟩ :=
    exists_classicalShrinkerGraph_of_smooth_chart e hV₁ ha₁ hG₁a hG₁ hImm₁ hTan₁ hres₁
  obtain ⟨Ω₂, φ₂, u₂, hΩ₂o, hΩ₂m, hφ₂0, hmaps₂, hφ₂s, hu₂s, _, hgr₂, hu₂0, hdu₂0, hC₂⟩ :=
    exists_classicalShrinkerGraph_of_smooth_chart e hV₂ ha₂ hG₂a hG₂ hImm₂ hTan₂ hres₂
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp (hΩ₁o.inter hΩ₂o) (frameCoord e p) ⟨hΩ₁m, hΩ₂m⟩
  let y₀ := frameCoord e p
  let Ω := Metric.ball y₀ δ₀
  have hsub₁ : Ω ⊆ Ω₁ := hball.trans inter_subset_left
  have hsub₂ : Ω ⊆ Ω₂ := hball.trans inter_subset_right
  have hC₁' : IsClassicalShrinkerGraphOn u₁ Ω :=
    ⟨hC₁.1.mono hsub₁, fun x hx ↦ hC₁.2 x (hsub₁ hx)⟩
  have hC₂' : IsClassicalShrinkerGraphOn u₂ Ω :=
    ⟨hC₂.1.mono hsub₂, fun x hx ↦ hC₂.2 x (hsub₂ hx)⟩
  refine ⟨δ₀, φ₁, φ₂, u₁, u₂, hδ₀, hφ₁0, hφ₂0,
    hmaps₁.mono_left hsub₁, hmaps₂.mono_left hsub₂,
    hφ₁s.mono hsub₁, hφ₂s.mono hsub₂,
    hu₁s.mono hsub₁, hu₂s.mono hsub₂,
    fun y hy ↦ hgr₁ y (hsub₁ hy), fun y hy ↦ hgr₂ y (hsub₂ hy),
    hu₁0, hu₂0, hdu₁0, hdu₂0, hC₁', hC₂', ?_⟩
  intro hord
  have heq : u₁ y₀ = u₂ y₀ := hu₁0.trans hu₂0.symm
  have hEq : EqOn u₁ u₂ Ω := by
    rcases hord with h | h
    · exact (eqOn_of_ordered_classicalShrinkerGraphs Metric.isOpen_ball
        (convex_ball y₀ δ₀).isPreconnected hC₂' hC₁' h (Metric.mem_ball_self hδ₀) heq.symm).symm
    · exact eqOn_of_ordered_classicalShrinkerGraphs Metric.isOpen_ball
        (convex_ball y₀ δ₀).isPreconnected hC₁' hC₂' h (Metric.mem_ball_self hδ₀) heq
  refine ⟨hEq, ?_⟩
  exact image_congr fun y hy ↦ by simp [frameGraphParam, hEq hy]

/-- Direct bridge from two `HasUnitSmoothShrinkerGraphAt` unit-component
smooth shrinker patches (produced by `HasLocalUnitComponents.smooth_graph` /
`exists_smooth_chart_of_submeasure`) sharing a contact point `p` and tangent
plane: both reparametrize as `C^∞` classical shrinker graphs over a common
open ball `Ω = Metric.ball (frameCoord e p) δ₀`, and local ordering yields
`EqOn u₁ u₂ Ω`. -/
public theorem exists_common_frame_coincidence_of_unitSmoothShrinkerGraphs
    [MeasurableSpace E] [BorelSpace E]
    (e : OrthonormalBasis (Fin 3) ℝ E)
    {Z₁ Z₂ : Measure (SurfaceVarifoldPoint E)} {U₀₁ U₀₂ : Set E} {p : E}
    (h₁ : HasUnitSmoothShrinkerGraphAt Z₁ U₀₁ p)
    (h₂ : HasUnitSmoothShrinkerGraphAt Z₂ U₀₂ p)
    (hTan₁ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e 2⟫_ℝ = 0)
    (hTan₂ : ∀ Q : SurfacePlane E,
      HasStrongSurfaceTangent (surfaceVarifoldMass Z₂).support p Q →
        ∀ v : E, Q.val v = v → ⟪v, e 2⟫_ℝ = 0) :
    ∃ (δ₀ : ℝ) (u₁ u₂ : Plane → ℝ),
      let y₀ := frameCoord e p
      let Ω := Metric.ball y₀ δ₀
      0 < δ₀ ∧
      ContDiffOn ℝ ∞ u₁ Ω ∧ ContDiffOn ℝ ∞ u₂ Ω ∧
      (∀ y ∈ Ω, frameGraphParam e u₁ y ∈ (surfaceVarifoldMass Z₁).support) ∧
      (∀ y ∈ Ω, frameGraphParam e u₂ y ∈ (surfaceVarifoldMass Z₂).support) ∧
      u₁ y₀ = ⟪p, e 2⟫_ℝ ∧ u₂ y₀ = ⟪p, e 2⟫_ℝ ∧
      fderiv ℝ u₁ y₀ = 0 ∧ fderiv ℝ u₂ y₀ = 0 ∧
      IsClassicalShrinkerGraphOn u₁ Ω ∧ IsClassicalShrinkerGraphOn u₂ Ω ∧
      (((∀ y ∈ Ω, u₁ y ≤ u₂ y) ∨ (∀ y ∈ Ω, u₂ y ≤ u₁ y)) →
        EqOn u₁ u₂ Ω ∧ frameGraphParam e u₁ '' Ω = frameGraphParam e u₂ '' Ω) := by
  obtain ⟨U₁, p₁, V₁, G₁, _, hc₁, hp₁, _, _, _, _, hsm₁, hres₁, hq₁, _, _⟩ := h₁
  obtain ⟨U₂, p₂, V₂, G₂, _, hc₂, hp₂, _, _, _, _, hsm₂, hres₂, hq₂, _, _⟩ := h₂
  obtain ⟨ha₁, hG₁a⟩ := hc₁.regular.1 p hp₁
  obtain ⟨ha₂, hG₂a⟩ := hc₂.regular.1 p hp₂
  have hImm₁ : Injective (fderiv ℝ G₁ (p₁ p)) :=
    (show LeftInverse p₁ (fderiv ℝ G₁ (p₁ p)) from
      fun v ↦ DFunLike.congr_fun (hc₁.regular.2.2 (p₁ p) ha₁).2.1 v).injective
  have hImm₂ : Injective (fderiv ℝ G₂ (p₂ p)) :=
    (show LeftInverse p₂ (fderiv ℝ G₂ (p₂ p)) from
      fun v ↦ DFunLike.congr_fun (hc₂.regular.2.2 (p₂ p) ha₂).2.1 v).injective
  have hT₁ : ∀ v : Plane, ⟪fderiv ℝ G₁ (p₁ p) v, e 2⟫_ℝ = 0 := by
    intro v
    let Q₁ := chartSurfacePlane G₁ (p₁ p) (hc₁.regular.2.2 (p₁ p) ha₁).2.2.2
    have hst : HasStrongSurfaceTangent (surfaceVarifoldMass Z₁).support p Q₁ := by
      rw [← hG₁a]
      exact (hq₁ (p₁ p) ha₁ Q₁).mpr rfl
    have hv : Q₁.val (fderiv ℝ G₁ (p₁ p) v) = fderiv ℝ G₁ (p₁ p) v := by
      apply Submodule.starProjection_eq_self_iff.mpr
      rw [span_frame_eq_range G₁ (p₁ p)]
      exact ⟨v, rfl⟩
    exact hTan₁ Q₁ hst _ hv
  have hT₂ : ∀ v : Plane, ⟪fderiv ℝ G₂ (p₂ p) v, e 2⟫_ℝ = 0 := by
    intro v
    let Q₂ := chartSurfacePlane G₂ (p₂ p) (hc₂.regular.2.2 (p₂ p) ha₂).2.2.2
    have hst : HasStrongSurfaceTangent (surfaceVarifoldMass Z₂).support p Q₂ := by
      rw [← hG₂a]
      exact (hq₂ (p₂ p) ha₂ Q₂).mpr rfl
    have hv : Q₂.val (fderiv ℝ G₂ (p₂ p) v) = fderiv ℝ G₂ (p₂ p) v := by
      apply Submodule.starProjection_eq_self_iff.mpr
      rw [span_frame_eq_range G₂ (p₂ p)]
      exact ⟨v, rfl⟩
    exact hTan₂ Q₂ hst _ hv
  obtain ⟨δ₀, φ₁, φ₂, u₁, u₂, hδ₀, _, _, hmaps₁, hmaps₂, _, _, hu₁s, hu₂s,
    hgr₁, hgr₂, hu₁0, hu₂0, hdu₁0, hdu₂0, hC₁, hC₂, hcoinc⟩ :=
    exists_common_frame_ordered_coincidence e hc₁.2.1 hc₂.2.1 ha₁ ha₂ hG₁a hG₂a
      hsm₁ hsm₂ hImm₁ hImm₂ hT₁ hT₂ hres₁ hres₂
  refine ⟨δ₀, u₁, u₂, hδ₀, hu₁s, hu₂s, ?_, ?_, hu₁0, hu₂0, hdu₁0, hdu₂0, hC₁, hC₂, hcoinc⟩
  · intro y hy
    rw [hgr₁ y hy]
    exact (hc₁.regular.2.2 (φ₁ y) (hmaps₁ hy)).1.1
  · intro y hy
    rw [hgr₂ y hy]
    exact (hc₂.regular.2.2 (φ₂ y) (hmaps₂ hy)).1.1

end

end LeanGeometry.Ilmanen1995
