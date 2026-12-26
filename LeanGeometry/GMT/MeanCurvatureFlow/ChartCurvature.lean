module

public import LeanGeometry.Geometry.Submanifold.Variation.Chart
public import LeanGeometry.Analysis.Calculus.SecondDerivative
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Chart invariance of the vector mean curvature

The curvature is the induced trace of the ambient Hessian in the normal
space. The chart dimension is arbitrary, and no normal orientation is chosen.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow

open Filter Function Set
open LeanGeometry.Huisken1990 (dualTangent contDiffAt_dualTangent)
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology
open LeanGeometry.Ilmanen1995

variable {n : ℕ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ambient second derivative projected to the normal complement of an
immersed chart's tangent space. -/
@[expose] public noncomputable def normalHessian (F : X → E) (x : X) (e : Fin n → X)
    (u v : X) : E :=
  (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F x (e i))))ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) x u v)

/-- An arbitrary material basis computes the normal trace as the sum in any
induced orthonormal basis. -/
public theorem chartMeanCurvatureVector_eq_sum_orthonormal
    (F : X → E) (e b : Module.Basis (Fin n) ℝ X) (x : X)
    (hb : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (b i))) :
    chartMeanCurvatureVector F e x = ∑ i, normalHessian F x b (b i) (b i) := by
  let T := fderiv ℝ F x
  let D := fderiv ℝ (fderiv ℝ F) x
  let A := e.toMatrix b
  let A' := b.toMatrix e
  let G := Matrix.gram ℝ (fun i ↦ T (e i))
  have hT (i : Fin n) : T (b i) = ∑ j, A j i • T (e j) := by
    calc
      _ = T (∑ j, e.repr (b i) j • e j) := congrArg T (e.sum_repr (b i)).symm
      _ = _ := by simp only [A, Module.Basis.toMatrix_apply, map_sum, map_smul]
  have hG : Matrix.gram ℝ (fun i ↦ T (b i)) = Aᵀ * (G * A) := by
    ext i j
    simp only [Matrix.gram_apply, hT, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, G]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hG1 : Matrix.gram ℝ (fun i ↦ T (b i)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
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
  have hSpan (d : Module.Basis (Fin n) ℝ X) :
      Submodule.span ℝ (range (fun i ↦ T (d i))) = LinearMap.range T.toLinearMap := by
    rw [Set.range_comp' T d]
    change Submodule.span ℝ (T.toLinearMap '' range d) = LinearMap.range T.toLinearMap
    rw [← Submodule.map_span, d.span_eq, Submodule.map_top]
  have hD (i : Fin n) : D (b i) (b i) =
      ∑ j, ∑ k, (A j i * A k i) • D (e j) (e k) := by
    calc
      _ = D (∑ j, A j i • e j) (∑ k, A k i • e k) := by
        simp only [A, Module.Basis.toMatrix_apply, Module.Basis.sum_repr]
      _ = _ := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  change (Submodule.span ℝ (range (fun i ↦ T (e i))))ᗮ.starProjection
      (∑ j, ∑ k, G⁻¹ j k • D (e j) (e k)) =
    ∑ i, (Submodule.span ℝ (range (fun i ↦ T (b i))))ᗮ.starProjection (D (b i) (b i))
  rw [hSpan e,hSpan b,← map_sum]
  congr 1
  simp only [hInv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, hD]
  calc
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (A j i * A k i) • D (e j) (e k) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The normal Hessian transforms covariantly under regular coordinate changes. -/
public theorem normalHessian_comp {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hSurj : Surjective (fderiv ℝ φ x)) (e : Module.Basis (Fin n) ℝ X) (u v : X) :
    normalHessian (F ∘ φ) x e u v =
      normalHessian F (φ x) (fun i ↦ fderiv ℝ φ x (e i))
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
  simp only [normalHessian, hD, ContinuousLinearMap.comp_apply, fderiv₂_chart_comp hφ hF]
  change Lᗮ.starProjection (fderiv ℝ F (φ x) (fderiv ℝ (fderiv ℝ φ) x u v) +
      fderiv ℝ (fderiv ℝ F) (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v)) = _
  rw [map_add, L.starProjection_orthogonal_apply_eq_zero (hfs _), zero_add]

omit [FiniteDimensional ℝ E] in
/-- Every regular immersed finite-dimensional chart admits a basis that is
orthonormal for its induced metric. -/
public theorem exists_orthonormal_inducedChartFrame [FiniteDimensional ℝ X]
    {F : X → E} {x : X} (hX : Module.finrank ℝ X = n)
    (hFx : Injective (fderiv ℝ F x)) :
    ∃ e : Module.Basis (Fin n) ℝ X, Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i)) := by
  let L := (fderiv ℝ F x).toLinearMap
  let A := LinearEquiv.ofInjective L hFx
  have hr : Module.finrank ℝ (LinearMap.range L) = n := A.finrank_eq.symm.trans hX
  let b := (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hr)
  refine ⟨b.toBasis.map A.symm, ?_⟩
  have hA (i : Fin n) : fderiv ℝ F x ((b.toBasis.map A.symm) i) = (b i : E) := by
    change (A (A.symm (b i)) : E) = (b i : E)
    rw [A.apply_symm_apply]
  simp_rw [hA]
  exact b.orthonormal

/-- Vector mean curvature is invariant under a smooth regular reparametrization. -/
public theorem chartMeanCurvatureVector_comp_basis [FiniteDimensional ℝ X]
    {F : X → E} {φ : X → X} {x : X}
    (hφ : ContDiffAt ℝ 2 φ x) (hF : ContDiffAt ℝ 2 F (φ x))
    (hBij : Bijective (fderiv ℝ φ x)) (hImm : Injective (fderiv ℝ F (φ x)))
    (e b : Module.Basis (Fin n) ℝ X) :
    chartMeanCurvatureVector (F ∘ φ) e x = chartMeanCurvatureVector F b (φ x) := by
  have hdim : Module.finrank ℝ X = n := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨v, hv⟩ := exists_orthonormal_inducedChartFrame hdim hImm
  let L : X ≃ₗ[ℝ] X := LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap hBij
  let u := v.map L.symm
  have hMap (i : Fin n) : fderiv ℝ φ x (u i) = v i := by
    change L (L.symm (v i)) = v i
    exact L.apply_symm_apply _
  have hu : Orthonormal ℝ (fun i ↦ fderiv ℝ (F ∘ φ) x (u i)) := by
    simpa only [fderiv_comp x (hF.differentiableAt (by norm_num))
      (hφ.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, hMap] using hv
  rw [chartMeanCurvatureVector_eq_sum_orthonormal (F ∘ φ) e u x hu,
    chartMeanCurvatureVector_eq_sum_orthonormal F b v (φ x) hv]
  apply Finset.sum_congr rfl
  intro i _
  rw [normalHessian_comp hφ hF hBij.surjective u, hMap i]
  simp_rw [hMap]

/-- At overlapping coordinate charts the vector curvature has the same value. -/
public theorem chartMeanCurvatureVector_eq_of_chart_overlap [FiniteDimensional ℝ X]
    {M : Type*} [TopologicalSpace M] (a b : OpenPartialHomeomorph M X) {p q : X → M}
    (hp : EqOn p a.symm a.target) (hq : EqOn q b.symm b.target)
    (hab : ContDiffOn ℝ 2 (a.symm.trans b) (a.symm.trans b).source)
    (hba : ContDiffOn ℝ 2 (b.symm.trans a) (b.symm.trans a).source)
    {F : M → E} {x : M} (hx : x ∈ a.source ∩ b.source)
    (hF : ContDiffAt ℝ 2 (F ∘ q) (b x))
    (hImm : Injective (fderiv ℝ (F ∘ q) (b x))) (e : Module.Basis (Fin n) ℝ X) :
    chartMeanCurvatureVector (F ∘ p) e (a x) =
      chartMeanCurvatureVector (F ∘ q) e (b x) := by
  let φ := a.symm.trans b
  have hax : a x ∈ φ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨a.map_source hx.1, by simpa only [mem_preimage, a.left_inv hx.1] using hx.2⟩
  have hφx : φ (a x) = b x := by rw [OpenPartialHomeomorph.trans_apply, a.left_inv hx.1]
  have hφ := hab.contDiffAt (φ.open_source.mem_nhds hax)
  have hφInv : DifferentiableAt ℝ φ.symm (φ (a x)) :=
    (hba.contDiffAt (φ.open_target.mem_nhds (φ.map_source hax))).differentiableAt (by norm_num)
  have hφDiff := hφ.differentiableAt (by norm_num)
  have hRight : (φ.symm : X → X) ∘ φ =ᶠ[𝓝 (a x)] id := φ.eventually_left_inverse hax
  have hLeft : (φ : X → X) ∘ φ.symm =ᶠ[𝓝 (φ (a x))] id :=
    φ.eventually_right_inverse (φ.map_source hax)
  have h1 : (fderiv ℝ φ.symm (φ (a x))).comp (fderiv ℝ φ (a x)) =
      ContinuousLinearMap.id ℝ X := by
    rw [← fderiv_comp (a x) hφInv hφDiff, hRight.fderiv_eq (𝕜 := ℝ), fderiv_id]
  have h2 : (fderiv ℝ φ (a x)).comp (fderiv ℝ φ.symm (φ (a x))) =
      ContinuousLinearMap.id ℝ X := by
    have hd : DifferentiableAt ℝ φ (φ.symm (φ (a x))) := by rwa [φ.left_inv hax]
    have hc := fderiv_comp (φ (a x)) hd hφInv
    rw [hLeft.fderiv_eq (𝕜 := ℝ), fderiv_id, φ.left_inv hax] at hc
    exact hc.symm
  have hBij : Bijective (fderiv ℝ φ (a x)) :=
    ⟨(show LeftInverse (fderiv ℝ φ.symm (φ (a x))) (fderiv ℝ φ (a x)) from
      fun v ↦ DFunLike.congr_fun h1 v).injective,
      (show RightInverse (fderiv ℝ φ.symm (φ (a x))) (fderiv ℝ φ (a x)) from
      fun v ↦ DFunLike.congr_fun h2 v).surjective⟩
  have hEq : F ∘ p =ᶠ[𝓝 (a x)] (F ∘ q) ∘ φ :=
    (φ.open_source.eventually_mem hax).mono fun z hz ↦ by
      have ht : z ∈ a.target := hz.1
      have hs : a.symm z ∈ b.source := hz.2
      change F (p z) = F (q (b (a.symm z)))
      rw [hp ht, hq (b.map_source hs), b.left_inv hs]
  have hCurv : chartMeanCurvatureVector (F ∘ p) e (a x) =
      chartMeanCurvatureVector ((F ∘ q) ∘ φ) e (a x) := by
    simp only [chartMeanCurvatureVector, hEq.fderiv_eq, hEq.fderiv.fderiv_eq]
  rw [hCurv, chartMeanCurvatureVector_comp_basis hφ (hφx ▸ hF) hBij (hφx ▸ hImm) e e, hφx]

public theorem normalProjection_eq_sub_dual_sum {v : Fin n → E}
    (hv : LinearIndependent ℝ v) (z : E) :
    (Submodule.span ℝ (range v))ᗮ.starProjection z =
      z - ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i := by
  let L := Submodule.span ℝ (range v)
  let p := ∑ i, ⟪dualTangent v i, z⟫_ℝ • v i
  have hmem : p ∈ L := L.sum_mem fun i _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self i))
  have hExpand (j : Fin n) : ∑ i, ⟪v j, v i⟫_ℝ • dualTangent v i = v j := by
    have hdet := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    unfold dualTangent
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hCoord (k : Fin n) :
        (∑ i, ⟪v j, v i⟫_ℝ * (Matrix.gram ℝ v)⁻¹ i k) = if j = k then 1 else 0 := by
      have h := congrFun (congrFun ((Matrix.gram ℝ v).mul_nonsing_inv
        (isUnit_iff_ne_zero.mpr hdet.ne')) j) k
      simpa only [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using h
    simp_rw [hCoord]
    simp
  have hPair (j : Fin n) : ⟪v j, p⟫_ℝ = ⟪v j, z⟫_ℝ := calc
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

/-- The normal Hessian depends continuously on the point of a regular chart. -/
public theorem continuousAt_normalHessian {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin n → X) (u w : X)
    (he : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (fun y ↦ normalHessian F y e u w) x := by
  let v (i : Fin n) (y : X) := fderiv ℝ F y (e i)
  let G (y : X) := Matrix.gram ℝ (fun i ↦ v i y)
  let d (y : X) := fderiv ℝ (fderiv ℝ F) y u w
  have hv (i : Fin n) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent he).det_pos.ne'
  have hGram : ContinuousAt G x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hv i).continuousAt.inner (hv j).continuousAt
  have hdetC : ContinuousAt (fun y ↦ (G y).det) x :=
    continuous_id.matrix_det.continuousAt.comp hGram
  have hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ v i y) :=
    (hdetC.eventually_ne hdet).mono fun _ hy ↦ Matrix.linearIndependent_of_det_gram_ne_zero hy
  have hd : ContinuousAt d x := by
    have hD := (hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)
    exact (hD.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hcont : ContinuousAt (fun y ↦ d y -
      ∑ i, ⟪dualTangent (fun j ↦ v j y) i, d y⟫_ℝ • v i y) x := by
    apply hd.sub
    exact tendsto_finsetSum _ fun i _ ↦
      (((contDiffAt_dualTangent hv he i).continuousAt).inner hd).smul (hv i).continuousAt
  exact hcont.congr_of_eventuallyEq (hframe.mono fun y hy ↦
    normalProjection_eq_sub_dual_sum hy _)

/-- Mean curvature in a regular chart varies continuously with the material point. -/
public theorem continuousAt_chartMeanCurvatureVector {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (e : Fin n → X)
    (hImm : LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    ContinuousAt (chartMeanCurvatureVector F e) x := by
  let v (w : X) (i : Fin n) := fderiv ℝ F w (e i)
  let G (w : X) := Matrix.gram ℝ (v w)
  have hv (i : Fin n) : ContDiffAt ℝ 1 (fun w ↦ v w i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hGram : ContinuousAt G x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hv i).continuousAt.inner (hv j).continuousAt
  have hdet : (G x).det ≠ 0 := (Matrix.posDef_gram_of_linearIndependent hImm).det_pos.ne'
  have hG : ContinuousAt (fun w ↦ (G w)⁻¹) x := by
    exact (continuousAt_matrix_inv (G x)
      (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)).comp hGram
  have hg (i j : Fin n) : ContinuousAt (fun w ↦ (G w)⁻¹ i j) x :=
    continuousAt_pi.mp (continuousAt_pi.mp hG i) j
  have hb (i j : Fin n) : ContinuousAt (fun w ↦ normalHessian F w e (e i) (e j)) x :=
    continuousAt_normalHessian hF e _ _ hImm
  have hEq : chartMeanCurvatureVector F e = fun w ↦
      ∑ i, ∑ j, (G w)⁻¹ i j • normalHessian F w e (e i) (e j) := by
    funext w
    simp only [chartMeanCurvatureVector, normalHessian, G, v, map_sum, map_smul]
  rw [hEq]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hg i j).smul (hb i j)

end LeanGeometry.GMT.MeanCurvatureFlow
