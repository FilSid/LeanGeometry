module

public import LeanGeometry.Ilmanen1995.GaussEquation
public import LeanGeometry.Huisken1990.ChartDivergence
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Ring

/-! # The squared second fundamental form in a surface chart

The two inverse Gram factors raise the two covariant indices of the normal
Hessian. In an induced orthonormal frame the resulting scalar is the sum of
the four squared normal-component norms.
-/

namespace LeanGeometry.Ilmanen1995

open Function Filter Set Huisken1990
open scoped ContDiff InnerProductSpace Topology Matrix

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The squared norm of the second fundamental form, obtained by contracting
two copies of the normal Hessian with the inverse induced metric. -/
@[expose] public noncomputable def chartSecondFundamentalSq
    (F : X → E) (e : Fin 2 → X) (x : X) : ℝ :=
  let G := Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i))
  let B (i j : Fin 2) := chartNormalHessian F x e (e i) (e j)
  ∑ i, ∑ j, ∑ k, ∑ l, G⁻¹ i k * G⁻¹ j l * ⟪B i j, B k l⟫_ℝ

/-- The Gram contraction is the sum of the squared normal Hessian entries
when the immersed frame is orthonormal at the point. -/
public theorem chartSecondFundamentalSq_eq_sum_norm_sq
    (F : X → E) (e : Fin 2 → X) (x : X)
    (he : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    chartSecondFundamentalSq F e x =
      ∑ i, ∑ j, ‖chartNormalHessian F x e (e i) (e j)‖ ^ 2 := by
  have hG : Matrix.gram ℝ (fun i ↦ fderiv ℝ F x (e i)) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simpa only [Matrix.gram_apply, Matrix.one_apply] using orthonormal_iff_ite.mp he i j
  simp [chartSecondFundamentalSq, hG, Matrix.one_apply, Fin.sum_univ_two]

/-- The geometric version of the scalar Gauss equation, with the same
second fundamental form energy used in arbitrary material frames. -/
public theorem chart_norm_mean_sq_sub_chartSecondFundamentalSq
    {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x) (e : Fin 2 → X)
    (he : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ‖∑ i, chartNormalHessian F x e (e i) (e i)‖ ^ 2 - chartSecondFundamentalSq F e x =
      2 * chartCurvatureNumerator (inducedChartMetric F) x e := by
  rw [chartSecondFundamentalSq_eq_sum_norm_sq F e x he]
  exact chart_norm_mean_sq_sub_norm_secondFundamental_sq hF e he

private theorem normalProjection_eq_sub_dual_sum {v : Fin 2 → E}
    (hv : LinearIndependent ℝ v) (z : E) :
    (Submodule.span ℝ (range v))ᗮ.starProjection z =
      z - ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i := by
  let L := Submodule.span ℝ (range v)
  let p := ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i
  have hmem : p ∈ L := L.sum_mem fun i _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hExpand (j : Fin 2) : ∑ i, ⟪v j, v i⟫_ℝ • dualTangent v i = v j := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    unfold dualTangent
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hCoord (k : Fin 2) :
        (∑ i, ⟪v j, v i⟫_ℝ * (Matrix.gram ℝ v)⁻¹ i k) = if j = k then 1 else 0 := by
      have h := congrFun (congrFun ((Matrix.gram ℝ v).mul_nonsing_inv
        (isUnit_iff_ne_zero.mpr hdet.ne')) j) k
      simpa only [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using h
    simp_rw [hCoord]
    simp
  have hPair (j : Fin 2) : ⟪v j, p⟫_ℝ = ⟪v j, z⟫_ℝ := calc
    _ = ⟪∑ i, ⟪v j, v i⟫_ℝ • dualTangent v i, z⟫_ℝ := by
      simp only [p, inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, mul_comm]
    _ = _ := congrArg (fun u : E ↦ ⟪u, z⟫_ℝ) (hExpand j)
  have hp : L.starProjection z = p := by
    apply L.eq_starProjection_of_mem_orthogonal hmem
    rw [Submodule.mem_orthogonal']
    intro u hu
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (z - p)).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      change ⟪z - p, v i⟫_ℝ = 0
      rw [real_inner_comm (v i) (z - p), inner_sub_right, hPair, sub_self]
    exact (Submodule.span_le.mpr hker) hu
  change Lᗮ.starProjection z = z - p
  rw [L.starProjection_orthogonal_val, hp]

/-- The normal Hessian can be computed by subtracting its tangent
projection written in the dual tangent frame. -/
public theorem chartNormalHessian_eq_sub_dual_sum
    (F : X → E) (e : Fin 2 → X) (x u w : X)
    (he : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    let v := fun i ↦ fderiv ℝ F x (e i)
    let d := fderiv ℝ (fderiv ℝ F) x u w
    chartNormalHessian F x e u w = d - ∑ i, ⟪dualTangent v i, d⟫_ℝ • v i :=
  normalProjection_eq_sub_dual_sum he _


omit [FiniteDimensional ℝ E] in
private theorem continuousAt_chartGram {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X) :
    ContinuousAt (fun y ↦ Matrix.gram ℝ (fun i ↦ fderiv ℝ F y (e i))) x := by
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ F y (e i)) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hv i).continuousAt.inner (hv j).continuousAt

/-- The normal Hessian depends continuously on the material point of a
regular `C²` chart. The dual-frame formula handles the varying normal plane. -/
public theorem continuousAt_chartNormalHessian {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X) (u w : X)
    (he : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (fun y ↦ chartNormalHessian F y e u w) x := by
  let v (i : Fin 2) (y : X) := fderiv ℝ F y (e i)
  let G (y : X) := Matrix.gram ℝ (fun i ↦ v i y)
  let d (y : X) := fderiv ℝ (fderiv ℝ F) y u w
  have hv (i : Fin 2) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent he).det_pos.ne'
  have hdetC : ContinuousAt (fun y ↦ (G y).det) x :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_chartGram hF e)
  have hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ v i y) :=
    (hdetC.eventually_ne hdet).mono fun _ hy ↦ Matrix.linearIndependent_of_det_gram_ne_zero hy
  have hd : ContinuousAt d x := by
    have hD := (hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact (hD.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hcont : ContinuousAt (fun y ↦ d y -
      ∑ i, ⟪dualTangent (fun j ↦ v j y) i, d y⟫_ℝ • v i y) x := by
    apply hd.sub
    have hterm (i : Fin 2) : ContinuousAt (fun y ↦ ⟪dualTangent (fun j ↦ v j y) i, d y⟫_ℝ • v i y) x :=
      (((contDiffAt_dualTangent hv he i).continuousAt).inner hd).smul (hv i).continuousAt
    simp only [Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)
  exact hcont.congr_of_eventuallyEq (hframe.mono fun y hy ↦ chartNormalHessian_eq_sub_dual_sum F e y u w hy)

/-- The contracted second fundamental form energy is continuous wherever
the `C²` immersion is regular. -/
public theorem continuousAt_chartSecondFundamentalSq {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin 2 → X)
    (he : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (chartSecondFundamentalSq F e) x := by
  let G (y : X) := Matrix.gram ℝ (fun i ↦ fderiv ℝ F y (e i))
  let B (i j : Fin 2) (y : X) := chartNormalHessian F y e (e i) (e j)
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent he).det_pos.ne'
  have hG : ContinuousAt (fun y ↦ (G y)⁻¹) x := by
    have hi : ContinuousAt (fun a : ℝ ↦ a⁻¹) (G x).det := continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (G x) (by simpa only [Ring.inverse_eq_inv'] using hi)).comp
      (continuousAt_chartGram hF e)
  have hg (i j : Fin 2) : ContinuousAt (fun y ↦ (G y)⁻¹ i j) x :=
    continuousAt_pi.mp (continuousAt_pi.mp hG i) j
  have hb (i j : Fin 2) : ContinuousAt (B i j) x :=
    continuousAt_chartNormalHessian hF e (e i) (e j) he
  change ContinuousAt (fun y ↦ ∑ i, ∑ j, ∑ k, ∑ l,
    (G y)⁻¹ i k * (G y)⁻¹ j l * ⟪B i j y, B k l y⟫_ℝ) x
  simp only [Fin.sum_univ_two]
  fun_prop

/-- The second Fréchet derivative of a composition of two chart maps, in
possibly different real normed spaces. -/
public theorem fderiv₂_chart_comp {Y V : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Y → V} {φ : X → Y} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x)) (u v : X) :
    fderiv ℝ (fderiv ℝ (F ∘ φ)) x u v =
      fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
        fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) := by
  have hNearF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 F (φ y) :=
    hφ.continuousAt.tendsto.eventually (hF.eventually (by norm_num))
  have hNear : fderiv ℝ (F ∘ φ) =ᶠ[𝓝 x] fun y ↦
      (fderiv ℝ F (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [hNearF, hφ.eventually (by norm_num)] with y hyF hyφ
    exact fderiv_comp y (hyF.differentiableAt (by norm_num)) (hyφ.differentiableAt (by norm_num))
  have hDφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDcomp := (hDF.hasFDerivAt.comp x (hφ.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    hDφ.hasFDerivAt
  simp only [Function.comp_apply] at hDcomp
  rw [hNear.fderiv_eq (𝕜 := ℝ), hDcomp.fderiv]
  rfl

/-- Under a smooth change of coordinates the normal Hessian is bilinear in
the transformed directions. The Hessian of the coordinate change contributes
a tangent vector, killed by the normal projection. -/
public theorem chartNormalHessian_comp {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hSurj : Surjective (fderiv ℝ φ x)) (e : Module.Basis (Fin 2) ℝ X) (u v : X) :
    chartNormalHessian (F ∘ φ) x e u v =
      chartNormalHessian F (φ x) (fun i ↦ fderiv ℝ φ x (e i))
        (fderiv ℝ φ x u) (fderiv ℝ φ x v) := by
  let L := Submodule.span ℝ (range (fun i ↦ fderiv ℝ F (φ x) (fderiv ℝ φ x (e i))))
  have hfs : ∀ z : X, fderiv ℝ F (φ x) z ∈ L := by
    intro z
    obtain ⟨w, rfl⟩ := hSurj z
    rw [← e.sum_repr w, map_sum, map_sum]
    refine L.sum_mem (fun i _ ↦ ?_)
    rw [map_smul, map_smul]
    exact L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hD := fderiv_comp x (hF.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  simp only [chartNormalHessian, hD, ContinuousLinearMap.comp_apply, fderiv₂_chart_comp hφ hF]
  change Lᗮ.starProjection (fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
      fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v)) = _
  rw [map_add, L.starProjection_orthogonal_apply_eq_zero (hfs _), zero_add]

/-- The actual normal quadratic energy is preserved by chart transition
when the material frame is transported by the differential of the chart change. -/
public theorem chartSecondFundamentalSq_comp {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hSurj : Surjective (fderiv ℝ φ x)) (e : Module.Basis (Fin 2) ℝ X) :
    chartSecondFundamentalSq (F ∘ φ) e x =
      chartSecondFundamentalSq F (fun i ↦ fderiv ℝ φ x (e i)) (φ x) := by
  have hD := fderiv_comp x (hF.differentiableAt (by norm_num)) (hφ.differentiableAt (by norm_num))
  simp only [chartSecondFundamentalSq, hD, ContinuousLinearMap.comp_apply,
    chartNormalHessian_comp hφ hF hSurj e]

/-- The inverse-Gram expression from an arbitrary material basis is the
squared normal Hessian norm measured in an induced orthonormal material basis. -/
public theorem chartSecondFundamentalSq_eq_sum_norm_sq_in_basis
    (F : X → E) (e b : Module.Basis (Fin 2) ℝ X) (x : X)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) :
    chartSecondFundamentalSq F e x = ∑ i, ∑ j, ‖chartNormalHessian F x b (b i) (b j)‖ ^ 2 := by
  let T := fderiv ℝ F x
  let D := fderiv ℝ (fderiv ℝ F) x
  let A := e.toMatrix b
  let A' := b.toMatrix e
  let G := Matrix.gram ℝ (fun i ↦ T (e i))
  let B (i j : Fin 2) := chartNormalHessian F x e (e i) (e j)
  have hT (i : Fin 2) : T (b i) = ∑ j, A j i • T (e j) := by
    calc
      _ = T (∑ j, e.repr (b i) j • e j) := congrArg T (e.sum_repr (b i)).symm
      _ = _ := by simp only [A, Module.Basis.toMatrix_apply, map_sum, map_smul]
  have hG : Matrix.gram ℝ (fun i ↦ T (b i)) = Aᵀ * (G * A) := by
    ext i j
    simp only [Matrix.gram_apply, hT, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, G]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hG1 : Matrix.gram ℝ (fun i ↦ T (b i)) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simpa only [Matrix.gram_apply, Matrix.one_apply] using orthonormal_iff_ite.mp hb i j
  have htrans : A'ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, show A * A' = 1 from e.toMatrix_mul_toMatrix_flip b,
      Matrix.transpose_one]
  have hProd : G * A = A'ᵀ := calc
    _ = (A'ᵀ * Aᵀ) * (G * A) := by rw [htrans, one_mul]
    _ = A'ᵀ * (Aᵀ * (G * A)) := Matrix.mul_assoc _ _ _
    _ = _ := by rw [← hG, hG1, mul_one]
  have hInv : G⁻¹ = A * Aᵀ := Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, hProd, htrans])
  have hSpan (d : Module.Basis (Fin 2) ℝ X) :
      Submodule.span ℝ (range (fun i ↦ T (d i))) = LinearMap.range T.toLinearMap := by
    rw [Set.range_comp' T d]
    change Submodule.span ℝ (T.toLinearMap '' range d) = LinearMap.range T.toLinearMap
    rw [← Submodule.map_span, d.span_eq, Submodule.map_top]
  have hB (i j : Fin 2) :
      chartNormalHessian F x b (b i) (b j) =
        ∑ k, ∑ l, (A k i * A l j) • B k l := by
    let L := Submodule.span ℝ (range (fun i ↦ T (e i)))
    unfold chartNormalHessian B
    change (Submodule.span ℝ (range (fun i ↦ T (b i))))ᗮ.starProjection (D (b i) (b j)) =
      ∑ k, ∑ l, (A k i * A l j) • Lᗮ.starProjection (D (e k) (e l))
    rw [(hSpan b).trans (hSpan e).symm]
    calc
      _ = Lᗮ.starProjection (D (∑ k, A k i • e k) (∑ l, A l j • e l)) := by
        simp only [A, L, Module.Basis.toMatrix_apply, Module.Basis.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  change (∑ i, ∑ j, ∑ k, ∑ l, G⁻¹ i k * G⁻¹ j l * ⟪B i j, B k l⟫_ℝ) = _
  simp only [hInv, Matrix.mul_apply, Matrix.transpose_apply, hB, ← real_inner_self_eq_norm_sq]
  simp only [Fin.sum_univ_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring


/-- Changing the material coordinate basis leaves the squared energy unchanged
at a regular chart point. -/
public theorem chartSecondFundamentalSq_basis_eq [FiniteDimensional ℝ X]
    (F : X → E) (e b : Module.Basis (Fin 2) ℝ X) (x : X)
    (hImm : Injective (fderiv ℝ F x)) :
    chartSecondFundamentalSq F e x = chartSecondFundamentalSq F b x := by
  have hdim : Module.finrank ℝ X = 2 := by simpa using Module.finrank_eq_card_basis e
  obtain ⟨u, hu⟩ := exists_orthonormal_inducedChartFrame hdim hImm
  exact (chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F e u x hu).trans
    (chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F b u x hu).symm

/-- The second fundamental form quadratic energy is nonnegative in any
material basis at a regular point. -/
public theorem chartSecondFundamentalSq_nonneg [FiniteDimensional ℝ X]
    (F : X → E) (e : Module.Basis (Fin 2) ℝ X) (x : X)
    (hImm : Injective (fderiv ℝ F x)) :
    0 ≤ chartSecondFundamentalSq F e x := by
  have hdim : Module.finrank ℝ X = 2 := by simpa using Module.finrank_eq_card_basis e
  obtain ⟨u, hu⟩ := exists_orthonormal_inducedChartFrame hdim hImm
  rw [chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F e u x hu]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A smooth change of regular chart leaves the normal quadratic energy
unchanged when its two coordinate bases are chosen independently. -/
public theorem chartSecondFundamentalSq_comp_basis [FiniteDimensional ℝ X]
    {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hφD : Bijective (fderiv ℝ φ x)) (hImm : Injective (fderiv ℝ F (φ x)))
    (e b : Module.Basis (Fin 2) ℝ X) :
    chartSecondFundamentalSq (F ∘ φ) e x = chartSecondFundamentalSq F b (φ x) := by
  let L := LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap hφD
  let e' := e.map L
  have he' (i : Fin 2) : e' i = fderiv ℝ φ x (e i) := by
    simp only [e', Module.Basis.map_apply, L, LinearEquiv.ofBijective_apply,
      ContinuousLinearMap.coe_coe]
  have htrans := chartSecondFundamentalSq_comp hφ hF hφD.2 e
  rw [← show (fun i ↦ e' i) = (fun i ↦ fderiv ℝ φ x (e i)) from funext he'] at htrans
  exact htrans.trans (chartSecondFundamentalSq_basis_eq F e' b (φ x) hImm)

end LeanGeometry.Ilmanen1995
