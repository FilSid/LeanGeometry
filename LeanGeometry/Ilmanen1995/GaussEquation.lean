module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-! # The Gauss equation in an immersed two-dimensional chart

The intrinsic coordinate numerator uses the induced metric derivatives and
the first-kind Christoffel coefficients. The extrinsic side uses the normal
projection of the ambient Hessian. The contraction supplies the pointwise
curvature identity used in Ilmanen's local Gauss–Bonnet estimate.
-/

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace LeanGeometry.Ilmanen1995

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficients of the metric induced by a chart in constant directions. -/
@[expose] public noncomputable def inducedChartMetric (F : X → E) (u v : X) (x : X) : ℝ :=
  ⟪fderiv ℝ F x u, fderiv ℝ F x v⟫_ℝ

/-- Christoffel coefficients of the first kind for a chart metric in constant directions. -/
@[expose] public noncomputable def chartChristoffelFirst (g : X → X → X → ℝ)
    (x u v w : X) : ℝ :=
  (fderiv ℝ (g v w) x u + fderiv ℝ (g u w) x v - fderiv ℝ (g u v) x w) / 2

private theorem hasFDerivAt_chartPartial {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (u : X) :
    HasFDerivAt (fun y ↦ fderiv ℝ F y u) ((fderiv ℝ (fderiv ℝ F) x).flip u) x := by
  have hD := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  simpa using hD.clm_apply (hasFDerivAt_const u x)

private theorem fderiv_inducedChartMetric {F : X → E} {x : X} (hF : ContDiffAt ℝ 2 F x)
    (u v w : X) : fderiv ℝ (inducedChartMetric F u v) x w =
      ⟪fderiv ℝ (fderiv ℝ F) x w u, fderiv ℝ F x v⟫_ℝ +
      ⟪fderiv ℝ F x u, fderiv ℝ (fderiv ℝ F) x w v⟫_ℝ := by
  have hh := ((hasFDerivAt_chartPartial hF u).inner ℝ (hasFDerivAt_chartPartial hF v)).fderiv
  unfold inducedChartMetric
  simpa [add_comm] using congrArg (fun L : X →L[ℝ] ℝ ↦ L w) hh

/-- For an induced metric, the lowered connection coefficient pairs the ambient Hessian with
a tangent vector. This identifies the curvature correction with the tangential Hessian. -/
public theorem chartChristoffelFirst_induced {F : X → E} {x : X} (hF : ContDiffAt ℝ 2 F x)
    (u v w : X) :
    chartChristoffelFirst (inducedChartMetric F) x u v w =
      ⟪fderiv ℝ (fderiv ℝ F) x u v, fderiv ℝ F x w⟫_ℝ := by
  simp only [chartChristoffelFirst, fderiv_inducedChartMetric hF]
  have hs := hF.isSymmSndFDerivAt (by simp)
  rw [hs.eq v u, hs.eq w u]
  have hc : ⟪fderiv ℝ F x v, fderiv ℝ (fderiv ℝ F) x u w⟫_ℝ =
      ⟪fderiv ℝ (fderiv ℝ F) x u w, fderiv ℝ F x v⟫_ℝ := real_inner_comm _ _
  rw [hc, hs.eq v w]
  ring

private theorem hasFDerivAt_chartPartial₂ {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 3 F x) (u v : X) :
    HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ F) y u v)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x).flip u).flip v) x := by
  have hreg := (hF.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hD := (hreg.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ F) y u)
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x).flip u) x := by
    simpa using hD.clm_apply (hasFDerivAt_const u x)
  simpa using h₂.clm_apply (hasFDerivAt_const v x)

private theorem hessian_metric {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x)
    (u v w z : X) :
    fderiv ℝ (fderiv ℝ (inducedChartMetric F u v)) x w z =
      ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x w z u, fderiv ℝ F x v⟫_ℝ +
      ⟪fderiv ℝ (fderiv ℝ F) x z u, fderiv ℝ (fderiv ℝ F) x w v⟫_ℝ +
      (⟪fderiv ℝ (fderiv ℝ F) x w u, fderiv ℝ (fderiv ℝ F) x z v⟫_ℝ +
        ⟪fderiv ℝ F x u, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x w z v⟫_ℝ) := by
  have hF2 : ContDiffAt ℝ 2 F x := hF.of_le (by norm_num)
  have heq :
      (fun y ↦ fderiv ℝ (inducedChartMetric F u v) y z) =ᶠ[𝓝 x]
        (fun y ↦ ⟪fderiv ℝ (fderiv ℝ F) y z u, fderiv ℝ F y v⟫_ℝ +
          ⟪fderiv ℝ F y u, fderiv ℝ (fderiv ℝ F) y z v⟫_ℝ) :=
    (hF2.eventually (by norm_num)).mono (fun _ hy ↦ fderiv_inducedChartMetric hy u v z)
  have hg : DifferentiableAt ℝ (fderiv ℝ (inducedChartMetric F u v)) x :=
    ((((hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const).inner ℝ
        ((hF.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hleft := hg.hasFDerivAt.clm_apply (hasFDerivAt_const z x)
  have hr := (((hasFDerivAt_chartPartial₂ hF z u).inner ℝ (hasFDerivAt_chartPartial hF2 v)).add
          ((hasFDerivAt_chartPartial hF2 u).inner ℝ (hasFDerivAt_chartPartial₂ hF z v))).fderiv
  have h := congrArg (fun L : X →L[ℝ] ℝ ↦ L w) ((hleft.fderiv.symm.trans (heq.fderiv_eq)).trans hr)
  simpa [add_comm, add_left_comm, add_assoc] using h

private theorem thirdDerivative_inner_symm {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x)
    (w u v : X) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x w u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x w v u := by
  have hF2 : ContDiffAt ℝ 2 F x := hF.of_le (by norm_num)
  have heq :
      (fun y ↦ fderiv ℝ (fderiv ℝ F) y u v) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ (fderiv ℝ F) y v u) :=
    (hF2.eventually (by norm_num)).mono (fun _ hy ↦ (hy.isSymmSndFDerivAt (by simp)).eq u v)
  have h := congrArg (fun L : X →L[ℝ] E ↦ L w)
    (((hasFDerivAt_chartPartial₂ hF u v).fderiv.symm.trans (heq.fderiv_eq (𝕜 := ℝ))).trans
      (hasFDerivAt_chartPartial₂ hF v u).fderiv)
  exact h

/-- The second-derivative part of the intrinsic curvature numerator of an induced metric
equals the ambient Hessian contraction. Third derivatives cancel by mixed-partial symmetry. -/
public theorem inducedMetric_curvature_second_derivative {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 3 F x) (u v : X) :
    fderiv ℝ (fderiv ℝ (inducedChartMetric F u v)) x u v -
      (fderiv ℝ (fderiv ℝ (inducedChartMetric F u u)) x v v +
        fderiv ℝ (fderiv ℝ (inducedChartMetric F v v)) x u u) / 2 =
      ⟪fderiv ℝ (fderiv ℝ F) x u u, fderiv ℝ (fderiv ℝ F) x v v⟫_ℝ -
        ‖fderiv ℝ (fderiv ℝ F) x u v‖ ^ 2 := by
  let A := fderiv ℝ F x
  let B := fderiv ℝ (fderiv ℝ F) x
  let C := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x
  -- The third derivatives cancel in this alternating combination.
  simp only [hessian_metric hF]
  change
    ⟪C u v u, A v⟫_ℝ + ⟪B v u, B u v⟫_ℝ + (⟪B u u, B v v⟫_ℝ + ⟪A u, C u v v⟫_ℝ) -
      ((⟪C v v u, A u⟫_ℝ + ⟪B v u, B v u⟫_ℝ + (⟪B v u, B v u⟫_ℝ + ⟪A u, C v v u⟫_ℝ)) +
        (⟪C u u v, A v⟫_ℝ + ⟪B u v, B u v⟫_ℝ + (⟪B u v, B u v⟫_ℝ + ⟪A v, C u u v⟫_ℝ))) / 2
      = ⟪B u u, B v v⟫_ℝ - ‖B u v‖ ^ 2
  have hB : B v u = B u v := (hF.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
    |>.isSymmSndFDerivAt (by simp)).eq v u
  have hC₁ : C u v u = C u u v := thirdDerivative_inner_symm hF u v u
  have hC₂ : C u v v = C v v u := by
    have ho : fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x u v =
        fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x v u :=
      ((hF.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq u v
    exact (congrArg (fun L : X →L[ℝ] E ↦ L v) ho).trans (thirdDerivative_inner_symm hF v u v)
  rw [hC₁, hC₂, hB]
  rw [← real_inner_self_eq_norm_sq]
  have ha : ⟪C v v u, A u⟫_ℝ = ⟪A u, C v v u⟫_ℝ := real_inner_comm _ _
  have hb : ⟪A v, C u u v⟫_ℝ = ⟪C u u v, A v⟫_ℝ := real_inner_comm _ _
  rw [ha, hb]
  ring


/-- The coordinate numerator of Gaussian curvature, with the sign convention that
the round sphere has positive curvature. For a positive metric the denominator
is the Gram determinant. This expression uses only the intrinsic metric and its derivatives. -/
@[expose] public noncomputable def chartCurvatureNumerator (g : X → X → X → ℝ)
    (x : X) (e : Fin 2 → X) : ℝ :=
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j ↦ g (e i) (e j) x)
  let C (i j k : Fin 2) := chartChristoffelFirst g x (e i) (e j) (e k)
  fderiv ℝ (fderiv ℝ (g (e 0) (e 1))) x (e 0) (e 1) -
    (fderiv ℝ (fderiv ℝ (g (e 0) (e 0))) x (e 1) (e 1) +
      fderiv ℝ (fderiv ℝ (g (e 1) (e 1))) x (e 0) (e 0)) / 2 +
    ∑ i, ∑ j, G⁻¹ i j * (C 0 1 i * C 0 1 j - C 0 0 i * C 1 1 j)

/-- A regular two-dimensional chart admits a frame orthonormal for the induced metric at
the given point. Pull an orthonormal basis of the range back through the differential. -/
public theorem exists_orthonormal_inducedChartFrame [FiniteDimensional ℝ X]
    {F : X → E} {x : X} (hX : Module.finrank ℝ X = 2)
    (hFx : Function.Injective (fderiv ℝ F x)) :
    ∃ e : Module.Basis (Fin 2) ℝ X, Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i)) := by
  let L := (fderiv ℝ F x).toLinearMap
  let A := LinearEquiv.ofInjective L hFx
  have hr : Module.finrank ℝ (LinearMap.range L) = 2 := A.finrank_eq.symm.trans hX
  let b := (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hr)
  refine ⟨b.toBasis.map A.symm, ?_⟩
  have hA (i : Fin 2) : fderiv ℝ F x ((b.toBasis.map A.symm) i) = (b i : E) := by
    change (A (A.symm (b i)) : E) = (b i : E)
    rw [A.apply_symm_apply]
  simp_rw [hA]
  exact b.orthonormal

variable [FiniteDimensional ℝ E]

/-- The vector second fundamental form of a Euclidean chart, as the orthogonal normal
projection of the ambient Hessian. The span is generated by the immersed tangent frame. -/
@[expose] public noncomputable def chartNormalHessian (F : X → E) (x : X) (e : Fin 2 → X)
    (u v : X) : E :=
  (Submodule.span ℝ (range (fun i ↦ fderiv ℝ F x (e i))))ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ F) x u v)

private theorem span_frame_starProjection {b : Fin 2 → E} (hb : Orthonormal ℝ b) (z : E) :
    (Submodule.span ℝ (range b)).starProjection z = ∑ i, ⟪z, b i⟫_ℝ • b i := by
  let L := Submodule.span ℝ (range b)
  let Y := ∑ i, ⟪z, b i⟫_ℝ • b i
  have hmem (i : Fin 2) : b i ∈ L := Submodule.subset_span (mem_range_self i)
  have hY : Y ∈ L :=
    L.sum_mem (fun i _ ↦ L.smul_mem _ (hmem i))
  have hYinner (i : Fin 2) : ⟪Y, b i⟫_ℝ = ⟪z, b i⟫_ℝ := by
    simp only [Y, sum_inner, real_inner_smul_left, orthonormal_iff_ite.mp hb, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply L.eq_starProjection_of_mem_orthogonal hY
  rw [Submodule.mem_orthogonal']
  intro w hw
  have hker : range b ⊆ LinearMap.ker (innerSL ℝ (z - Y)).toLinearMap := by
    rintro _ ⟨i, rfl⟩
    change ⟪z - Y, b i⟫_ℝ = 0
    rw [inner_sub_left, hYinner, sub_self]
  exact (Submodule.span_le.mpr hker) hw

/-- Pairing two normal projections subtracts the two tangential coordinate products from
the ambient inner product. -/
public theorem inner_normalProjection_eq_sub_sum {b : Fin 2 → E} (hb : Orthonormal ℝ b) (z w : E) :
    let L := Submodule.span ℝ (range b)
    ⟪Lᗮ.starProjection z, Lᗮ.starProjection w⟫_ℝ =
      ⟪z, w⟫_ℝ - ∑ i, (⟪z, b i⟫_ℝ * ⟪w, b i⟫_ℝ) := by
  dsimp only
  let L := Submodule.span ℝ (range b)
  change ⟪Lᗮ.starProjection z, Lᗮ.starProjection w⟫_ℝ = _
  have hId : Lᗮ.starProjection (Lᗮ.starProjection w) = Lᗮ.starProjection w :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ w)
  rw [Lᗮ.inner_starProjection_left_eq_right, hId,
    L.starProjection_orthogonal_val, inner_sub_right, span_frame_starProjection hb w]
  simp only [inner_sum, real_inner_smul_right, mul_comm]

/-- Pointwise Gauss equation for a Euclidean surface chart in a frame which is orthonormal
for the induced metric at the point. The ambient codimension is arbitrary. -/
public theorem chart_gauss_equation {F : X → E} {x : X} (hF : ContDiffAt ℝ 3 F x)
    (e : Fin 2 → X) (he : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    chartCurvatureNumerator (inducedChartMetric F) x e =
      ⟪chartNormalHessian F x e (e 0) (e 0), chartNormalHessian F x e (e 1) (e 1)⟫_ℝ -
        ‖chartNormalHessian F x e (e 0) (e 1)‖ ^ 2 := by
  have hG : Matrix.of (fun i j ↦ inducedChartMetric F (e i) (e j) x) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simpa only [inducedChartMetric, Matrix.of_apply, Matrix.one_apply] using
      (orthonormal_iff_ite.mp he i j)
  simp only [chartCurvatureNumerator, hG, inv_one, Matrix.one_apply,
    chartChristoffelFirst_induced (hF.of_le (by norm_num)), ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, inducedMetric_curvature_second_derivative hF]
  simp only [chartNormalHessian, ← real_inner_self_eq_norm_sq]
  -- The two Christoffel terms subtract the tangential Hessian contributions.
  rw [inner_normalProjection_eq_sub_sum he, inner_normalProjection_eq_sub_sum he]
  simp only [Finset.sum_sub_distrib]
  ring

/-- The twice-Gaussian-curvature contraction with the mean curvature taken as the full trace.
The frame is orthonormal for the induced metric, so its Gram determinant is one. -/
public theorem chart_norm_mean_sq_sub_norm_secondFundamental_sq {F : X → E} {x : X}
    (hF : ContDiffAt ℝ 3 F x) (e : Fin 2 → X)
    (he : Orthonormal ℝ (fun i ↦ fderiv ℝ F x (e i))) :
    let B i j := chartNormalHessian F x e (e i) (e j)
    ‖∑ i, B i i‖ ^ 2 - (∑ i, ∑ j, ‖B i j‖ ^ 2) =
      2 * chartCurvatureNumerator (inducedChartMetric F) x e := by
  dsimp only
  rw [chart_gauss_equation hF e he]
  let B i j := chartNormalHessian F x e (e i) (e j)
  change ‖∑ i, B i i‖ ^ 2 - (∑ i, ∑ j, ‖B i j‖ ^ 2) =
    2 * (⟪B 0 0, B 1 1⟫_ℝ - ‖B 0 1‖ ^ 2)
  have hB : B 1 0 = B 0 1 := by
    dsimp only [B, chartNormalHessian]
    have hF2 : ContDiffAt ℝ 2 F x := hF.of_le (by norm_num)
    rw [(hF2.isSymmSndFDerivAt (by simp)).eq (e 1) (e 0)]
  simp only [Fin.sum_univ_two, hB]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hc : ⟪B 1 1, B 0 0⟫_ℝ = ⟪B 0 0, B 1 1⟫_ℝ := real_inner_comm _ _
  rw [hc]
  ring

end LeanGeometry.Ilmanen1995
