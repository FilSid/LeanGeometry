module

public import LeanGeometry.Ilmanen1995.GaussEquation
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Connection-form structure equation for a surface chart

For the ordered orthonormal frame `U,V` we use the connection form
`ω(h) = ⟪D_h U,V⟫`. With this convention `dω = -K dA`.
-/

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace LeanGeometry.Ilmanen1995

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The connection 1-form of an ordered orthonormal tangent frame along an immersion.
Ambient differentiation computes the connection coefficient because the second vector is tangent. -/
@[expose] public noncomputable def chartConnectionForm (U V : X → E) (x : X) :
    X [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    ((innerSL ℝ (V x)).comp (fderiv ℝ U x))

/-- The connection form evaluated in a chart direction. -/
public theorem chartConnectionForm_apply (U V : X → E) (x : X) (w : Fin 1 → X) :
    chartConnectionForm U V x w = ⟪fderiv ℝ U x (w 0), V x⟫_ℝ := by
  change ⟪V x, fderiv ℝ U x (w 0)⟫_ℝ = _
  exact real_inner_comm _ _

private theorem fderiv_chartConnectionForm_apply {U V : X → E} {x : X}
    (hU : ContDiffAt ℝ 2 U x) (hV : DifferentiableAt ℝ V x) (u : X) (w : Fin 1 → X) :
    fderiv ℝ (fun y ↦ chartConnectionForm U V y w) x u =
      ⟪fderiv ℝ (fderiv ℝ U) x u (w 0), V x⟫_ℝ + ⟪fderiv ℝ U x (w 0), fderiv ℝ V x u⟫_ℝ := by
  have hD := ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hpartial : HasFDerivAt (fun y ↦ fderiv ℝ U y (w 0))
      ((fderiv ℝ (fderiv ℝ U) x).flip (w 0)) x := by
    simpa using hD.clm_apply (hasFDerivAt_const (w 0) x)
  simp_rw [chartConnectionForm_apply]
  simpa [add_comm] using
    congrArg (fun L : X →L[ℝ] ℝ ↦ L u) ((hpartial.inner ℝ hV.hasFDerivAt).fderiv)

/-- The two Hessian terms in the exterior derivative cancel by equality of mixed partials. -/
public theorem extDeriv_chartConnectionForm_apply {U V : X → E} {x : X}
    (hU : ContDiffAt ℝ 2 U x) (hV : DifferentiableAt ℝ V x) (u v : X) :
    extDeriv (chartConnectionForm U V) x ![u, v] =
      ⟪fderiv ℝ U x v, fderiv ℝ V x u⟫_ℝ - ⟪fderiv ℝ U x u, fderiv ℝ V x v⟫_ℝ := by
  have hDU := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hinner : DifferentiableAt ℝ (fun y ↦ innerSL ℝ (V y)) x :=
    (innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).differentiableAt.comp x hV
  have hform : DifferentiableAt ℝ (chartConnectionForm U V) x := by
    let I : (X →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (X [⋀^Fin 1]→L[ℝ] ℝ) :=
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    exact I.toContinuousLinearEquiv.differentiableAt.comp x (hinner.clm_comp hDU)
  rw [extDeriv_apply hform]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
    fderiv ℝ (fun y ↦ chartConnectionForm U V y (i.removeNth ![u, v])) x (![u, v] i)) = _
  simp only [Fin.sum_univ_two, fderiv_chartConnectionForm_apply hU hV]
  change (1 : ℤ) • (⟪fderiv ℝ (fderiv ℝ U) x u v, V x⟫_ℝ +
      ⟪fderiv ℝ U x v, fderiv ℝ V x u⟫_ℝ) +
    (-1 : ℤ) • (⟪fderiv ℝ (fderiv ℝ U) x v u, V x⟫_ℝ +
      ⟪fderiv ℝ U x u, fderiv ℝ V x v⟫_ℝ) = _
  rw [(hU.isSymmSndFDerivAt (by simp)).eq v u]
  simp only [one_smul, neg_one_smul]
  ring


private theorem inner_fderiv_self_eq_zero {W : X → E} {x : X} (hW : DifferentiableAt ℝ W x)
    (hunit : ∀ᶠ y in 𝓝 x, ⟪W y, W y⟫_ℝ = 1) (w : X) :
    ⟪fderiv ℝ W x w, W x⟫_ℝ = 0 := by
  have heq : (fun y ↦ ⟪W y, W y⟫_ℝ) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := hunit
  have hh := (hW.hasFDerivAt.inner ℝ hW.hasFDerivAt).fderiv.symm.trans (heq.fderiv_eq (𝕜 := ℝ))
  have hw : ⟪W x, fderiv ℝ W x w⟫_ℝ + ⟪fderiv ℝ W x w, W x⟫_ℝ = 0 := by
    simpa using congrArg (fun L : X →L[ℝ] ℝ ↦ L w) hh
  rw [real_inner_comm (fderiv ℝ W x w) (W x)] at hw
  linarith

variable [FiniteDimensional ℝ E]

/-- The curvature structure equation for a Euclidean surface chart in a smooth moving
orthonormal frame. The basis records the coordinate frame at the point, and its ordered
determinant gives the oriented area form there. The curvature numerator is Gaussian curvature
since the induced metric is orthonormal on that basis. -/
public theorem extDeriv_chartConnectionForm_eq_neg_curvature_smul_det
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x)
    (e : Module.Basis (Fin 2) ℝ X) (P : Fin 2 → X → X)
    (hP : ∀ i, ContDiffAt ℝ 2 (P i) x) (hPx : ∀ i, P i x = e i)
    (hframe : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ fderiv ℝ F y (P i y))) :
    (extDeriv (chartConnectionForm (fun y ↦ fderiv ℝ F y (P 0 y))
      (fun y ↦ fderiv ℝ F y (P 1 y))) x).toAlternatingMap =
      (-chartCurvatureNumerator (inducedChartMetric F) x e) • e.det := by
  let W (i : Fin 2) (y : X) := fderiv ℝ F y (P i y)
  let b (i : Fin 2) := fderiv ℝ F x (e i)
  let L := Submodule.span ℝ (range b)
  let B (i j : Fin 2) := chartNormalHessian F x e (e i) (e j)
  have hWx (i : Fin 2) : W i x = b i := by simp [W, b, hPx]
  have hb : Orthonormal ℝ b := by simpa [b, hPx] using hframe.self_of_nhds
  have hDF := hF.fderiv_right (m := 2) (by norm_num)
  have hW (i : Fin 2) : ContDiffAt ℝ 2 (W i) x := hDF.clm_apply (hP i)
  have hself (i : Fin 2) (w : X) : ⟪fderiv ℝ (W i) x w, b i⟫_ℝ = 0 := by
    rw [← hWx i]
    refine inner_fderiv_self_eq_zero ((hW i).differentiableAt (by norm_num)) ?_ w
    filter_upwards [hframe] with y hy
    simpa only [W, eq_self, ite_true] using (orthonormal_iff_ite.mp hy i i)
  have hDF_mem (w : X) : fderiv ℝ F x w ∈ L := by
    rw [← e.sum_repr w, map_sum]
    refine L.sum_mem (fun i _ ↦ ?_)
    rw [map_smul]
    exact L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hnormal (i j : Fin 2) :
      Lᗮ.starProjection (fderiv ℝ (W j) x (e i)) = B i j := by
    have hd := fderiv_clm_apply (hDF.differentiableAt (by norm_num))
      ((hP j).differentiableAt (by norm_num))
    change Lᗮ.starProjection (fderiv ℝ (fun y ↦ fderiv ℝ F y (P j y)) x (e i)) = B i j
    rw [hd]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, hPx]
    rw [L.starProjection_orthogonal_apply_eq_zero (hDF_mem _), zero_add]
    rfl
  have hpair (i j : Fin 2) :
      ⟪fderiv ℝ (W 0) x (e i), fderiv ℝ (W 1) x (e j)⟫_ℝ = ⟪B i 0, B j 1⟫_ℝ := by
    have hn := inner_normalProjection_eq_sub_sum hb
      (fderiv ℝ (W 0) x (e i)) (fderiv ℝ (W 1) x (e j))
    change ⟪Lᗮ.starProjection _, Lᗮ.starProjection _⟫_ℝ = _ at hn
    rw [hnormal i 0, hnormal j 1] at hn
    simpa only [Fin.sum_univ_two, hself 0, hself 1, zero_mul, mul_zero, add_zero, sub_zero] using hn.symm
  have hB : B 1 0 = B 0 1 := by
    dsimp only [B, chartNormalHessian]
    have hF2 : ContDiffAt ℝ 2 F x := hF.of_le (by norm_num)
    rw [(hF2.isSymmSndFDerivAt (by simp)).eq (e 1) (e 0)]
  let dω := extDeriv (chartConnectionForm (W 0) (W 1)) x
  change dω.toAlternatingMap = _
  rw [dω.toAlternatingMap.eq_smul_basis_det e]
  congr 1
  have he : (e : Fin 2 → X) = ![e 0, e 1] := by
    funext i
    fin_cases i <;> rfl
  have happly : dω e = ⟪B 1 0, B 0 1⟫_ℝ - ⟪B 0 0, B 1 1⟫_ℝ := by
    calc
      dω e = dω ![e 0, e 1] := congrArg dω he
      _ = _ := by
        dsimp only [dω]
        rw [extDeriv_chartConnectionForm_apply (hW 0) ((hW 1).differentiableAt (by norm_num)),
          hpair 1 0, hpair 0 1]
  change dω e = _
  rw [happly, hB, real_inner_self_eq_norm_sq, chart_gauss_equation hF e hb]
  ring


omit [FiniteDimensional ℝ E] in
/-- Rotating an orthonormal frame through a differentiable angle adds the exact
form of the angle to its connection 1-form. -/
public theorem chartConnectionForm_rotate
    {U V : X → E} {θ : X → ℝ} {x : X}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hθ : DifferentiableAt ℝ θ x)
    (hframe : ∀ᶠ y in 𝓝 x, Orthonormal ℝ ![U y, V y]) :
    chartConnectionForm
      (fun y ↦ Real.cos (θ y) • U y + Real.sin (θ y) • V y)
      (fun y ↦ -Real.sin (θ y) • U y + Real.cos (θ y) • V y) x =
      chartConnectionForm U V x +
        extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ X (Fin 0) (θ y)) x := by
  have hu : ∀ᶠ y in 𝓝 x, ⟪U y, U y⟫_ℝ = 1 := hframe.mono fun y hy ↦ by
    simpa using (orthonormal_iff_ite.mp hy (0 : Fin 2) 0)
  have hv : ∀ᶠ y in 𝓝 x, ⟪V y, V y⟫_ℝ = 1 := hframe.mono fun y hy ↦ by
    simpa using (orthonormal_iff_ite.mp hy (1 : Fin 2) 1)
  have huv : (fun y ↦ ⟪U y, V y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 := hframe.mono fun y hy ↦ by
    simpa using (orthonormal_iff_ite.mp hy (0 : Fin 2) 1)
  have hvu : ⟪V x, U x⟫_ℝ = 0 := (real_inner_comm _ _).trans huv.self_of_nhds
  rw [extDeriv_constOfIsEmpty]
  ext1 w
  let t := w 0
  have horth : ⟪fderiv ℝ V x t, U x⟫_ℝ = -⟪fderiv ℝ U x t, V x⟫_ℝ := by
    have hh := (hU.hasFDerivAt.inner ℝ hV.hasFDerivAt).fderiv.symm.trans (huv.fderiv_eq (𝕜 := ℝ))
    have ht : ⟪U x, fderiv ℝ V x t⟫_ℝ + ⟪fderiv ℝ U x t, V x⟫_ℝ = 0 := by
      simpa using congrArg (fun L : X →L[ℝ] ℝ ↦ L t) hh
    rw [real_inner_comm (fderiv ℝ V x t) (U x)] at ht
    linarith only [ht]
  have hrot :
      fderiv ℝ (fun y ↦ Real.cos (θ y) • U y + Real.sin (θ y) • V y) x t =
        Real.cos (θ x) • fderiv ℝ U x t + (-Real.sin (θ x) * fderiv ℝ θ x t) • U x +
          (Real.sin (θ x) • fderiv ℝ V x t + (Real.cos (θ x) * fderiv ℝ θ x t) • V x) := by
    have h := ((hθ.hasFDerivAt.cos.smul hU.hasFDerivAt).add
      (hθ.hasFDerivAt.sin.smul hV.hasFDerivAt)).fderiv
    change fderiv ℝ ((fun y ↦ Real.cos (θ y)) • U + (fun y ↦ Real.sin (θ y)) • V) x t = _
    simpa using congrArg (fun L : X →L[ℝ] E ↦ L t) h
  rw [ContinuousAlternatingMap.add_apply, chartConnectionForm_apply, chartConnectionForm_apply]
  change ⟪fderiv ℝ (fun y ↦ Real.cos (θ y) • U y + Real.sin (θ y) • V y) x t,
      -Real.sin (θ x) • U x + Real.cos (θ x) • V x⟫_ℝ =
    ⟪fderiv ℝ U x t, V x⟫_ℝ + fderiv ℝ θ x t
  rw [hrot]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_fderiv_self_eq_zero hU hu, inner_fderiv_self_eq_zero hV hv,
    hu.self_of_nhds, hv.self_of_nhds, huv.self_of_nhds, hvu, horth,
    mul_zero, zero_add, add_zero, mul_one]
  linear_combination (⟪fderiv ℝ U x t, V x⟫_ℝ + fderiv ℝ θ x t) *
    Real.sin_sq_add_cos_sq (θ x)

end LeanGeometry.Ilmanen1995
