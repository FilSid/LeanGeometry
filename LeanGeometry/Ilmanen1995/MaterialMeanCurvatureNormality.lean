module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import LeanGeometry.Ilmanen1995.MaterialGaussTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Normality of the actual chart and material mean curvature -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory
open scoped InnerProductSpace

section Chart

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inverse-Gram Hessian trace defining the mean curvature vector
lies in the orthogonal complement of the actual chart tangent span. -/
public theorem chartMeanCurvatureVector_mem_orthogonal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : X → E) (e : ι → X) (x : X) :
    chartMeanCurvatureVector F e x ∈
      (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The actual second fundamental form is normal for every pair of
material directions. -/
public theorem chartNormalHessian_mem_orthogonal
    (F : X → E) (x : X) (e : Fin 2 → X) (u v : X) :
    chartNormalHessian F x e u v ∈
      (Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i)))ᗮ :=
  Submodule.starProjection_apply_mem _ _

/-- The chart mean curvature has the same pairing with any displacement
from a spatial center as with its normal projection. -/
public theorem inner_chartMeanCurvatureVector_chartNormalPosition
    (F : X → E) (e : Fin 2 → X) (y : E) (x : X) :
    ⟪chartMeanCurvatureVector F e x, chartNormalPosition F e y x⟫_ℝ =
      ⟪chartMeanCurvatureVector F e x, F x - y⟫_ℝ := by
  let L := Submodule.span ℝ (range fun i ↦ fderiv ℝ F x (e i))
  have hH : chartMeanCurvatureVector F e x ∈ Lᗮ :=
    chartMeanCurvatureVector_mem_orthogonal F e x
  have hz : ⟪chartMeanCurvatureVector F e x, L.starProjection (F x - y)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (L.inner_right_of_mem_orthogonal
      (L.starProjection_apply_mem (F x - y)) hH)
  change ⟪chartMeanCurvatureVector F e x, Lᗮ.starProjection (F x - y)⟫_ℝ = _
  rw [L.starProjection_orthogonal_val, inner_sub_right, hz, sub_zero]

/-- The vector shrinker square has its geometric radial mixed term in
arbitrary codimension and relative to the specified spatial center. -/
public theorem norm_chartShrinkerResidual_sq_eq
    (τ : ℝ) (F : X → E) (e : Fin 2 → X) (y : E) (x : X) :
    ‖chartShrinkerResidual τ F e y x‖ ^ 2 =
      ‖chartMeanCurvatureVector F e x‖ ^ 2 +
        2 * (2 * τ)⁻¹ * ⟪chartMeanCurvatureVector F e x, F x - y⟫_ℝ +
        ((2 * τ)⁻¹) ^ 2 * ‖chartNormalPosition F e y x‖ ^ 2 := by
  rw [chartShrinkerResidual, norm_add_sq_real, real_inner_smul_right,
    inner_chartMeanCurvatureVector_chartNormalPosition, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- In a regular two-dimensional chart the square of the full mean
curvature is at most twice the squared second fundamental form. -/
public theorem chartMeanCurvatureVector_norm_sq_le_two_secondFundamentalSq [FiniteDimensional ℝ X]
    (F : X → E) (e : Module.Basis (Fin 2) ℝ X) (x : X)
    (hImm : Injective (fderiv ℝ F x)) :
    ‖chartMeanCurvatureVector F e x‖ ^ 2 ≤ 2 * chartSecondFundamentalSq F e x := by
  have hDim : Module.finrank ℝ X = 2 := by
    rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  obtain ⟨b, hb⟩ := exists_orthonormal_inducedChartFrame hDim hImm
  rw [chartMeanCurvatureVector_eq_sum_orthonormal F e b x hb,
    chartSecondFundamentalSq_eq_sum_norm_sq_in_basis F e b x hb]
  let B (i j : Fin 2) := chartNormalHessian F x b (b i) (b j)
  change ‖∑ i, B i i‖ ^ 2 ≤ 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2
  simp only [Fin.sum_univ_two]
  have hNorm := (sq_le_sq₀ (norm_nonneg (B 0 0 + B 1 1))
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (B 0 0) (B 1 1))
  nlinarith only [hNorm, sq_nonneg (‖B 0 0‖ - ‖B 1 1‖), sq_nonneg ‖B 0 1‖, sq_nonneg ‖B 1 0‖]

end Chart

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The projection onto the native material tangent plane annihilates the
actual mean curvature at each material point. -/
public theorem tangentPlane_projection_meanCurvature_eq_zero (S : ProperImmersedSurfaceSlice M E)
    (x : M) : (S.tangentPlane x).val (S.meanCurvature x) = 0 := by
  let i := (S.cover x).choose
  let F := S.position ∘ S.inverse i
  let z := S.charts i x
  let L := Submodule.span ℝ (range fun j ↦ fderiv ℝ F z (frame j))
  change L.starProjection (chartMeanCurvatureVector F frame z) = 0
  have hH : chartMeanCurvatureVector F frame z ∈ Lᗮ :=
    chartMeanCurvatureVector_mem_orthogonal F frame z
  exact congrArg Subtype.val (L.orthogonalProjectionOnto_eq_zero_iff.mpr hH)

/-- Mean curvature pairs to zero with the tangent projection of any
ambient vector. This uses the material plane, even at self-intersections. -/
public theorem inner_meanCurvature_tangentProjection_eq_zero (S : ProperImmersedSurfaceSlice M E)
    (x : M) (v : E) : ⟪S.meanCurvature x, (S.tangentPlane x).val v⟫_ℝ = 0 := by
  obtain ⟨L, _, hL⟩ := (S.tangentPlane x).property
  have hz : L.starProjection (S.meanCurvature x) = 0 :=
    hL ▸ S.tangentPlane_projection_meanCurvature_eq_zero x
  have hker : S.meanCurvature x ∈ L.starProjection.ker := hz
  rw [L.ker_starProjection] at hker
  rw [← hL, real_inner_comm]
  exact L.inner_right_of_mem_orthogonal (L.starProjection_apply_mem v) hker

/-- An arbitrary ambient displacement has the same mean-curvature
pairing as its projection onto the native normal space. -/
public theorem inner_meanCurvature_normalDisplacement (S : ProperImmersedSurfaceSlice M E)
    (x : M) (v : E) :
    ⟪S.meanCurvature x, surfaceVarifoldNormalPosition (v, S.tangentPlane x)⟫_ℝ =
      ⟪S.meanCurvature x, v⟫_ℝ := by
  change ⟪S.meanCurvature x, v - (S.tangentPlane x).val v⟫_ℝ = _
  rw [inner_sub_right, S.inner_meanCurvature_tangentProjection_eq_zero, sub_zero]

/-- The radial curvature pairing is bounded by the product of the mean
curvature norm and the normal displacement norm. -/
public theorem abs_inner_meanCurvature_position_sub_le (S : ProperImmersedSurfaceSlice M E)
    (x : M) (y : E) :
    |⟪S.meanCurvature x, S.position x - y⟫_ℝ| ≤ ‖S.meanCurvature x‖ *
      ‖surfaceVarifoldNormalPosition (S.position x - y, S.tangentPlane x)‖ := by
  rw [← S.inner_meanCurvature_normalDisplacement x (S.position x - y)]
  exact abs_real_inner_le_norm _ _

/-- Pointwise expansion of the actual material defect square with the
radial position in its mixed term. -/
public theorem norm_residual_sq_eq (S : ProperImmersedSurfaceSlice M E) (τ : ℝ) (x : M) :
    ‖S.residual τ x‖ ^ 2 =
      ‖S.meanCurvature x‖ ^ 2 + 2 * (2 * τ)⁻¹ * ⟪S.meanCurvature x, S.position x⟫_ℝ +
        ((2 * τ)⁻¹) ^ 2 * ‖S.normalPosition x‖ ^ 2 := by
  have hInner : ⟪S.meanCurvature x, S.normalPosition x⟫_ℝ =
      ⟪S.meanCurvature x, S.position x⟫_ℝ :=
    S.inner_meanCurvature_normalDisplacement x (S.position x)
  rw [residual, norm_add_sq_real, real_inner_smul_right, hInner, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- At each material point, the actual mean-curvature square is bounded
by twice the second fundamental form square computed in any chart
containing the point. -/
public theorem norm_meanCurvature_sq_le_two_chartSecondFundamentalSq
    (S : ProperImmersedSurfaceSlice M E) {i : ℕ} {x : M} (hx : x ∈ (S.charts i).source) :
    ‖S.meanCurvature x‖ ^ 2 ≤ 2 * chartSecondFundamentalSq (S.position ∘ S.inverse i)
      (Module.Basis.finTwoProd ℝ) (S.charts i x) := by
  have hMean := materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent hx
  change S.meanCurvature x = _ at hMean
  have hBasis : (frame : Fin 2 → Plane) = ⇑(Module.Basis.finTwoProd ℝ) := by
    funext j
    fin_cases j <;> simp
  have hImm : Injective (fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x)) :=
    LinearMap.injective_of_linearIndependent
      (f := (fderiv ℝ (S.position ∘ S.inverse i) (S.charts i x)).toLinearMap)
      (by rw [hBasis, (Module.Basis.finTwoProd ℝ).span_eq])
      (S.frameIndependent i _ ((S.charts i).map_source hx))
  rw [hMean, hBasis]
  exact chartMeanCurvatureVector_norm_sq_le_two_secondFundamentalSq _ _ _ hImm

/-- If a measurable carrier field agrees almost everywhere with the
material mean curvature after the position–plane pushforward, then it is
normal almost everywhere on the carrier. The agreement is a separate
hypothesis for immersions with overlapping material sheets. -/
public theorem ae_inner_carrierMeanCurvature_tangentProjection_eq_zero_of_material_eq
    [OpensMeasurableSpace M] [MeasurableSpace E] [BorelSpace E] (S : ProperImmersedSurfaceSlice M E)
    {H : SurfaceVarifoldPoint E → E} (hH : Measurable H)
    (hEq : ∀ᵐ x ∂S.area, H (S.position x, S.tangentPlane x) = S.meanCurvature x) :
    ∀ᵐ q ∂S.varifold, ∀ v : E, ⟪H q, q.2.val v⟫_ℝ = 0 := by
  let f (x : M) : SurfaceVarifoldPoint E := (S.position x, S.tangentPlane x)
  have hf : Measurable f :=
    S.proper.continuous.measurable.prodMk S.continuous_tangentPlane.measurable
  have hEval : Continuous (fun q : (E →L[ℝ] E) × E ↦ q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hProjFun : Measurable (fun q : SurfaceVarifoldPoint E ↦ q.2.val) :=
    (continuous_subtype_val.comp continuous_snd).measurable
  have hproj : Measurable (fun q : SurfaceVarifoldPoint E ↦ q.2.val (H q)) :=
    hEval.measurable.comp (hProjFun.prodMk hH)
  have hzero : ∀ᵐ q ∂S.varifold, q.2.val (H q) = 0 := by
    change ∀ᵐ q ∂S.area.map f, q.2.val (H q) = 0
    apply (ae_map_iff hf.aemeasurable (measurableSet_eq_fun hproj measurable_const)).mpr
    filter_upwards [hEq] with x hx
    change (S.tangentPlane x).val (H (S.position x, S.tangentPlane x)) = 0
    rw [hx, S.tangentPlane_projection_meanCurvature_eq_zero]
  filter_upwards [hzero] with q hq v
  obtain ⟨L, _, hL⟩ := q.2.property
  have hker : H q ∈ L.starProjection.ker := (congrArg (fun L : E →L[ℝ] E ↦ L (H q)) hL).trans hq
  rw [L.ker_starProjection] at hker
  rw [← hL, real_inner_comm]
  exact L.inner_right_of_mem_orthogonal (L.starProjection_apply_mem v) hker

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
