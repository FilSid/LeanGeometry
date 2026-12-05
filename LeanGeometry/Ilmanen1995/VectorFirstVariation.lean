module

public import LeanGeometry.Huisken1990.ChartIntegration
public import LeanGeometry.Huisken1990.InducedArea
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First variation in a Euclidean material chart of arbitrary codimension

The mean curvature vector is the full induced trace of the normal Hessian.
In the divergence formula, differentiating the orthogonality of the normal
part of the test field produces the pairing with the mean curvature vector.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open Huisken1990 (chartDivergence_of_components chartGradient contDiffAt_dualTangent
  dualTangent hasDerivAt_surfaceDensity surfaceDensity)

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangential divergence of a material vector field, contracted in the
immersed frame and its inverse-Gram dual frame. -/
@[expose] public noncomputable def chartTangentDivergence (F : X → E) (e : ι → X) (Y : X → E)
    (x : X) : ℝ :=
  ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, fderiv ℝ Y x (e i)⟫_ℝ

variable [FiniteDimensional ℝ E]

/-- The full trace of the vector second fundamental form of a Euclidean
immersion, expressed as the normal projection of the inverse-Gram Hessian
trace. For a round sphere it points inward. -/
@[expose] public noncomputable def chartMeanCurvatureVector (F : X → E) (e : ι → X) (x : X) : E :=
  let v (i : ι) := fderiv ℝ F x (e i)
  let L := Submodule.span ℝ (range v)
  Lᗮ.starProjection (∑ i, ∑ j, (Matrix.gram ℝ v)⁻¹ i j • (fderiv ℝ (fderiv ℝ F) x (e i) (e j)))

/-- Differentiating the normality of a material vector field yields minus
its pairing with the actual mean curvature vector. -/
public theorem chartTangentDivergence_eq_neg_inner_mean_of_normal (F : X → E) (e : ι → X)
    {N : X → E} {x : X} (hF : ContDiffAt ℝ 2 F x) (hN : DifferentiableAt ℝ N x)
    (hNormal : ∀ᶠ y in 𝓝 x, ∀ j, ⟪fderiv ℝ F y (e j), N y⟫_ℝ = 0) :
    chartTangentDivergence F e N x = -⟪chartMeanCurvatureVector F e x, N x⟫_ℝ := by
  let v (i : ι) := fderiv ℝ F x (e i)
  let L := Submodule.span ℝ (range v)
  have hNm : N x ∈ Lᗮ := by
    have hker : range v ⊆ LinearMap.ker (innerSL ℝ (N x)).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      exact (real_inner_comm _ _).trans (hNormal.self_of_nhds i)
    rw [Submodule.mem_orthogonal']
    intro y hy
    exact (Submodule.span_le.mpr hker) hy
  have hPair (i j : ι) :
      ⟪v j, fderiv ℝ N x (e i)⟫_ℝ = -⟪fderiv ℝ (fderiv ℝ F) x (e i) (e j), N x⟫_ℝ := by
    have hF' : HasFDerivAt (fun y ↦ fderiv ℝ F y (e j))
        ((fderiv ℝ (fderiv ℝ F) x).flip (e j)) x := by
      have hD := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      simpa using hD.clm_apply (hasFDerivAt_const (e j) x)
    have hZ : (fun y ↦ ⟪fderiv ℝ F y (e j), N y⟫_ℝ) =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      hNormal.mono fun _ hy ↦ hy j
    have hDeriv := (hF'.inner ℝ hN.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hZ)
    have h := DFunLike.congr_fun hDeriv (e i)
    change ⟪v j, fderiv ℝ N x (e i)⟫_ℝ +
      ⟪fderiv ℝ (fderiv ℝ F) x (e i) (e j), N x⟫_ℝ = 0 at h
    exact eq_neg_of_add_eq_zero_left h
  have hProj : Lᗮ.starProjection (N x) = N x := Submodule.starProjection_eq_self_iff.mpr hNm
  change (∑ i, ⟪dualTangent v i, fderiv ℝ N x (e i)⟫_ℝ) =
    -⟪Lᗮ.starProjection (∑ i, ∑ j, (Matrix.gram ℝ v)⁻¹ i j •
      (fderiv ℝ (fderiv ℝ F) x (e i) (e j))), N x⟫_ℝ
  rw [Lᗮ.inner_starProjection_left_eq_right, hProj]
  simp only [dualTangent, sum_inner, real_inner_smul_left, hPair, mul_neg, Finset.sum_neg_distrib]

omit [FiniteDimensional ℝ E] in
private theorem chartTangentDivergence_sub (F : X → E) (e : ι → X)
    {Y W : X → E} {x : X} (hY : DifferentiableAt ℝ Y x) (hW : DifferentiableAt ℝ W x) :
    chartTangentDivergence F e (Y - W) x =
      chartTangentDivergence F e Y x - chartTangentDivergence F e W x := by
  simp only [chartTangentDivergence, fderiv_sub hY hW, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

/-- The actual coordinate flux of a material vector field obeys the
arbitrary-codimension first variation divergence identity. -/
public theorem chartDivergence_vector {F Y : X → E} (e : ι → X) {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hY : DifferentiableAt ℝ Y x)
    (hframe : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i ↦ fderiv ℝ F y (e i))) :
    (∑ i, deriv (fun s : ℝ ↦ surfaceDensity F e (x + s • e i) *
      ⟪dualTangent (fun j ↦ fderiv ℝ F (x + s • e i) (e j)) i, Y (x + s • e i)⟫_ℝ) 0) =
      surfaceDensity F e x *
        (chartTangentDivergence F e Y x + ⟪chartMeanCurvatureVector F e x, Y x⟫_ℝ) := by
  let v (i : ι) (y : X) := fderiv ℝ F y (e i)
  let β (i : ι) (y : X) := ⟪dualTangent (fun j ↦ v j y) i, Y y⟫_ℝ
  let V (y : X) := ∑ i, β i y • v i y
  let W := Y - V
  let L := Submodule.span ℝ (range (fun i ↦ v i x))
  have hv (i : ι) : ContDiffAt ℝ 1 (v i) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hβ (i : ι) : DifferentiableAt ℝ (β i) x :=
    ((contDiffAt_dualTangent hv hframe.self_of_nhds i).differentiableAt one_ne_zero).inner ℝ hY
  have hVD : DifferentiableAt ℝ V x :=
    DifferentiableAt.fun_sum fun i _ ↦ (hβ i).smul ((hv i).differentiableAt one_ne_zero)
  have hWD : DifferentiableAt ℝ W x := hY.sub hVD
  have hNormal : ∀ᶠ y in 𝓝 x, ∀ j, ⟪v j y, W y⟫_ℝ = 0 := by
    filter_upwards [hframe] with y hy j
    have hProjPair : ⟪v j y, V y⟫_ℝ = ⟪v j y, Y y⟫_ℝ := by
      let vy (i : ι) := v i y
      have hExpansion : ∑ i, ⟪vy j, vy i⟫_ℝ • dualTangent vy i = vy j := by
        have hdet := (Matrix.posDef_gram_of_linearIndependent hy).det_pos
        unfold dualTangent
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_smul]
        have hCoord (k : ι) :
            (∑ i, ⟪vy j, vy i⟫_ℝ * (Matrix.gram ℝ vy)⁻¹ i k) = if j = k then 1 else 0 := by
          have hh := congrFun (congrFun ((Matrix.gram ℝ vy).mul_nonsing_inv
            (isUnit_iff_ne_zero.mpr hdet.ne')) j) k
          simpa only [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using hh
        simp_rw [hCoord]
        simp
      change ⟪vy j, ∑ i, ⟪dualTangent vy i, Y y⟫_ℝ • vy i⟫_ℝ = ⟪vy j, Y y⟫_ℝ
      calc
        _ = ⟪∑ i, ⟪vy j, vy i⟫_ℝ • dualTangent vy i, Y y⟫_ℝ := by
          simp only [inner_sum, real_inner_smul_right, sum_inner, real_inner_smul_left, mul_comm]
        _ = _ := congrArg (fun z : E ↦ ⟪z, Y y⟫_ℝ) hExpansion
    change ⟪v j y, Y y - V y⟫_ℝ = 0
    rw [inner_sub_right, hProjPair, sub_self]
  have hVMem : V x ∈ L := L.sum_mem (fun i _ ↦ L.smul_mem _ (Submodule.subset_span (mem_range_self i)))
  have hHMem : chartMeanCurvatureVector F e x ∈ Lᗮ := Submodule.starProjection_apply_mem _ _
  have hHV : ⟪chartMeanCurvatureVector F e x, V x⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp hHMem _ hVMem)
  have hHW : ⟪chartMeanCurvatureVector F e x, W x⟫_ℝ = ⟪chartMeanCurvatureVector F e x, Y x⟫_ℝ := by
    change ⟪chartMeanCurvatureVector F e x, Y x - V x⟫_ℝ = _
    rw [inner_sub_right, hHV, sub_zero]
  have hDivW := chartTangentDivergence_eq_neg_inner_mean_of_normal F e hF hWD hNormal
  rw [hHW, chartTangentDivergence_sub F e hY hVD] at hDivW
  have hDivV : chartTangentDivergence F e V x =
      chartTangentDivergence F e Y x + ⟪chartMeanCurvatureVector F e x, Y x⟫_ℝ := by
    linarith only [hDivW]
  have hFlux := chartDivergence_of_components (F := F) (N := fun _ ↦ (0 : E)) (Y := V) e
    (β := β) (ψ := fun _ ↦ 0) hF hframe.self_of_nhds (differentiableAt_const _) hβ
    (differentiableAt_const _) (by simp) (Eventually.of_forall fun y ↦ by simp [V, v])
  rw [← hDivV]
  simpa only [β, v, zero_mul, sub_zero, chartTangentDivergence] using hFlux

omit [FiniteDimensional ℝ E] [NormedSpace ℝ X] in
private theorem continuous_mul_of_tsupport_subset {U : Set X} (hU : IsOpen U)
    {f g : X → ℝ} (hf : Continuous f) (hg : ContinuousOn g U)
    (hSupport : tsupport f ⊆ U) : Continuous (fun x ↦ f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have hOpen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    have hOutside : ∀ᶠ y in 𝓝 x, y ∉ tsupport f :=
      hOpen.eventually_mem (fun h ↦ hx (hSupport h))
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [hOutside] with y hy
    have hy0 : f y = 0 := notMem_support.mp (fun h ↦ hy (subset_tsupport f h))
    rw [hy0, zero_mul]

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
private theorem integral_cutoff_divergence_on_open [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {U : Set X} (hU : IsOpen U) {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hSupport : tsupport χ ⊆ U)
    {B : ι → X → ℝ} (hB : ∀ i, ContDiffOn ℝ 1 (B i) U) :
    (∫ x, χ x * ∑ i, fderiv ℝ (B i) x (e i) ∂μ) =
      -(∫ x, ∑ i, fderiv ℝ χ x (e i) * B i x ∂μ) := by
  have hLeft (i : ι) : Integrable (fun x ↦ χ x * fderiv ℝ (B i) x (e i)) μ := by
    have hContinuous : Continuous (fun x ↦ χ x * fderiv ℝ (B i) x (e i)) :=
      continuous_mul_of_tsupport_subset hU hχ.continuous
        (((hB i).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const) hSupport
    exact hContinuous.integrable_of_hasCompactSupport hc.mul_right
  have hRight (i : ι) : Integrable (fun x ↦ fderiv ℝ χ x (e i) * B i x) μ :=
    (continuous_mul_of_tsupport_subset hU
      ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hB i).continuousOn
      ((tsupport_fderiv_apply_subset ℝ (e i)).trans hSupport)).integrable_of_hasCompactSupport
        (hc.fderiv_apply ℝ (e i)).mul_right
  have hProduct (i : ι) : Integrable (fun x ↦ χ x * B i x) μ := by
    have hContinuous := continuous_mul_of_tsupport_subset hU hχ.continuous (hB i).continuousOn hSupport
    exact hContinuous.integrable_of_hasCompactSupport hc.mul_right
  have hPart (i : ι) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (hRight i) (hLeft i) (hProduct i)
      (fun x _ ↦ hχ.differentiable_one x)
      (fun _ hx ↦ ((hB i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hSupport hx)))
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hLeft i), integral_finsetSum _ (fun i _ ↦ hRight i)]
  simp only [hPart, Finset.sum_neg_distrib]

/-- First variation with a material cutoff supported compactly in an open
immersion chart. The ambient test field is pulled back through the immersion.
The formula is valid in arbitrary finite ambient codimension, with the
full vector mean curvature and the chart-induced Gram area density. -/
public theorem firstVariation_vector_with_cutoff [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {U : Set X} (hU : IsOpen U) {F : X → E} {Y : E → E}
    (hF : ContDiffOn ℝ 2 F U) (hY : ∀ x ∈ U, ContDiffAt ℝ 1 Y (F x))
    (hframe : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    (∫ x, χ x * (surfaceDensity F e x *
      (chartTangentDivergence F e (Y ∘ F) x + ⟪chartMeanCurvatureVector F e x, Y (F x)⟫_ℝ)) ∂μ) =
      -(∫ x, surfaceDensity F e x * ⟪chartGradient F e χ x, Y (F x)⟫_ℝ ∂μ) := by
  let B (i : ι) (x : X) := surfaceDensity F e x *
    ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, Y (F x)⟫_ℝ
  have hB (i : ι) : ContDiffOn ℝ 1 (B i) U := fun x hx ↦
    (Huisken1990.contDiffAt_chartFlux e ((hF x hx).contDiffAt (hU.mem_nhds hx)) (hY x hx)
      (hframe x hx) i).contDiffWithinAt
  have hd (x : X) (hx : x ∈ U) (i : ι) :
      deriv (fun s : ℝ ↦ B i (x + s • e i)) 0 = fderiv ℝ (B i) x (e i) := by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • e i) (e i) 0 := by
      convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id 0).smul_const (e i)) using 1
      · rfl
      · simp
    have hb : DifferentiableAt ℝ (B i) x :=
      ((hB i).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
    have hb' : HasFDerivAt (B i) (fderiv ℝ (B i) x) (x + (0 : ℝ) • e i) := by
      simpa using hb.hasFDerivAt
    exact (hb'.comp_hasDerivAt 0 hl).deriv
  calc
    _ = ∫ x, χ x * ∑ i, fderiv ℝ (B i) x (e i) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · have hFx := (hF x hx).contDiffAt (hU.mem_nhds hx)
        have hYx := ((hY x hx).differentiableAt one_ne_zero).comp x (hFx.differentiableAt (by norm_num))
        have hNear := (hU.eventually_mem hx).mono hframe
        change χ x * _ = χ x * ∑ i, fderiv ℝ (B i) x (e i)
        simp_rw [← hd x hx]
        exact congrArg (χ x * ·) (chartDivergence_vector e hFx hYx hNear).symm
      · have hzero : χ x = 0 := notMem_support.mp (fun h ↦ hx (hχU (subset_tsupport χ h)))
        rw [hzero, zero_mul, zero_mul]
    _ = _ := by
      rw [integral_cutoff_divergence_on_open μ e hU hχ hχc hχU hB]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [B, chartGradient, sum_inner, real_inner_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [FiniteDimensional ℝ E] in
private theorem fderiv_material_slice {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : DifferentiableAt ℝ F (t, x)) (u : X) :
    fderiv ℝ (fun y ↦ F (t, y)) x u = fderiv ℝ F (t, x) (0, u) := by
  change fderiv ℝ (F ∘ Prod.mk t) x u = _
  rw [(hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem fderiv_slice_velocity {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : ContDiffAt ℝ 2 F (t, x)) :
    HasFDerivAt (fun y ↦ fderiv ℝ F (t, y) (1, 0))
      (((fderiv ℝ (fderiv ℝ F) (t, x)).flip (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
  have hD := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hV : HasFDerivAt (fun y ↦ fderiv ℝ F y (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (t, x)).flip (1, 0)) (t, x) := by
    simpa using hD.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × X) (t, x))
  exact hV.comp x (hasFDerivAt_prodMk_right t x)

omit [FiniteDimensional ℝ E] in
/-- The time derivative of chart area density is its product with the
tangential divergence of the actual material velocity. -/
public theorem hasDerivAt_chartArea_of_vector_velocity {F : ℝ × X → E} {t : ℝ} {x : X}
    (e : ι → X) (hF : ContDiffAt ℝ 2 F (t, x))
    (hFrame : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t, x) (0, e i))) :
    HasDerivAt (fun s ↦ Real.sqrt (Huisken1990.chartMetric F e (s, x)).det)
      (Real.sqrt (Huisken1990.chartMetric F e (t, x)).det *
        chartTangentDivergence (fun y ↦ F (t, y)) e (fun y ↦ fderiv ℝ F (t, y) (1, 0)) x) t := by
  let b (i : ι) : ℝ × X := (0, e i)
  let d : ℝ × X := (1, 0)
  let J := surfaceDensity F b (t, x)
  let A := fderiv ℝ (fderiv ℝ F) (t, x)
  let D := J * ∑ i, ⟪dualTangent (fun j ↦ fderiv ℝ F (t, x) (b j)) i, A d (b i)⟫_ℝ
  have h₀ : HasDerivAt (fun s : ℝ ↦ surfaceDensity F b ((t, x) + s • d)) D (t - t) := by
    rw [sub_self]
    exact hasDerivAt_surfaceDensity b hF hFrame d
  have hShift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hTime := h₀.scomp (h := fun s : ℝ ↦ s - t) t hShift
  have hEq : (fun s ↦ surfaceDensity F b ((t, x) + (s - t) • d)) =
      fun s ↦ Real.sqrt (Huisken1990.chartMetric F e (s, x)).det := by
    funext s
    have hArg : (t, x) + (s - t) • d = (s, x) := by
      apply Prod.ext
      · change t + (s - t) * 1 = s
        ring
      · change x + (s - t) • 0 = x
        simp
    rw [hArg]
    rfl
  have hfD := (fderiv_slice_velocity hF).fderiv
  have hVelocity (i : ι) : fderiv ℝ (fun y ↦ fderiv ℝ F (t, y) (1, 0)) x (e i) = A d (b i) := by
    rw [hfD]
    exact (hF.isSymmSndFDerivAt (by simp)).eq (b i) d
  have hDensity : Real.sqrt (Huisken1990.chartMetric F e (t, x)).det = J := rfl
  have hDerivative : Real.sqrt (Huisken1990.chartMetric F e (t, x)).det *
      chartTangentDivergence (fun y ↦ F (t, y)) e (fun y ↦ fderiv ℝ F (t, y) (1, 0)) x = D := by
    simp only [hDensity, chartTangentDivergence, hVelocity,
      fderiv_material_slice (hF.differentiableAt (by norm_num))]
    rfl
  rw [hDerivative]
  have hTime' : HasDerivAt (fun s ↦ surfaceDensity F b ((t, x) + (s - t) • d)) D t := by
    simpa only [Function.comp_def, one_smul] using hTime
  rwa [hEq] at hTime'

/-- The classical vector mean curvature equation implies the pointwise
area-density derivative `-‖H‖² J` in arbitrary ambient codimension. -/
public theorem hasDerivAt_chartArea_of_vector_mcf {F : ℝ × X → E} {t : ℝ} {x : X}
    (e : ι → X) (hF : ContDiffAt ℝ 2 F (t, x))
    (hFrame : LinearIndependent ℝ (fun i ↦ fderiv ℝ F (t, x) (0, e i)))
    (hFlow : ∀ᶠ y in 𝓝 x,
      fderiv ℝ F (t, y) (1, 0) = chartMeanCurvatureVector (fun z ↦ F (t, z)) e y) :
    HasDerivAt (fun s ↦ Real.sqrt (Huisken1990.chartMetric F e (s, x)).det)
      (-(‖chartMeanCurvatureVector (fun y ↦ F (t, y)) e x‖ ^ 2) *
        Real.sqrt (Huisken1990.chartMetric F e (t, x)).det) t := by
  let Ft (y : X) := F (t, y)
  let V (y : X) := fderiv ℝ F (t, y) (1, 0)
  have hFt : ContDiffAt ℝ 2 Ft x := hF.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hNormal : ∀ᶠ y in 𝓝 x, ∀ i, ⟪fderiv ℝ Ft y (e i), V y⟫_ℝ = 0 := by
    filter_upwards [hFlow] with y hy i
    have hy' : V y = chartMeanCurvatureVector Ft e y := hy
    rw [hy']
    let L := Submodule.span ℝ (range (fun j ↦ fderiv ℝ Ft y (e j)))
    have hH : chartMeanCurvatureVector Ft e y ∈ Lᗮ := Submodule.starProjection_apply_mem _ _
    exact (Submodule.mem_orthogonal _ _).mp hH _ (Submodule.subset_span (mem_range_self i))
  have hTrace := chartTangentDivergence_eq_neg_inner_mean_of_normal Ft e (N := V)
    hFt (fderiv_slice_velocity hF).differentiableAt hNormal
  have hVx : V x = chartMeanCurvatureVector Ft e x := hFlow.self_of_nhds
  rw [hVx, real_inner_self_eq_norm_sq] at hTrace
  have hTime := hasDerivAt_chartArea_of_vector_velocity e hF hFrame
  change HasDerivAt _ (Real.sqrt (Huisken1990.chartMetric F e (t, x)).det *
    chartTangentDivergence Ft e V x) t at hTime
  rw [hTrace, mul_comm] at hTime
  exact hTime

omit [FiniteDimensional ℝ E] in
public theorem contDiffOn_vector_chart_area_density {F : ℝ × X → E}
    (e : ι → X) {S : Set (ℝ × X)} (hS : IsOpen S) (hF : ContDiffOn ℝ 2 F S)
    (hFrame : ∀ z ∈ S, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i))) :
    ContDiffOn ℝ 1 (fun z ↦ Real.sqrt (Huisken1990.chartMetric F e z).det) S := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  have hv (i : ι) : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ F y (0, e i)) z :=
    (((hF z hz).contDiffAt (hS.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  have hg (i j : ι) :
      ContDiffAt ℝ 1 (fun y ↦ Huisken1990.chartMetric F e y i j) z :=
    (hv i).inner ℝ (hv j)
  let D : (ι → ℝ) [⋀^ι]→L[ℝ] ℝ :=
    { Matrix.detRowAlternating with cont := continuous_id.matrix_det }
  have hm : ContDiffAt ℝ 1 (fun y i j ↦ Huisken1990.chartMetric F e y i j) z :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hg i j
  have hDet : ContDiffAt ℝ 1 (fun y ↦ (Huisken1990.chartMetric F e y).det) z :=
    D.1.contDiff.contDiffAt.comp z hm
  exact hDet.sqrt (Matrix.posDef_gram_of_linearIndependent (hFrame z hz)).det_pos.ne'

/-- For mean curvature flow in a fixed material chart, differentiate
the induced area weighted by a time-dependent material function and
a spatial cutoff compactly supported in the open chart. The time
derivative of the weight is taken at a fixed material point. -/
public theorem hasDerivAt_integral_chartArea_of_vector_mcf [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {I : Set ℝ} {U : Set X} (hI : IsOpen I) (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ I) {F : ℝ × X → E} (hF : ContDiffOn ℝ 2 F (I ×ˢ U))
    (hFrame : ∀ z ∈ I ×ˢ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F z (0, e i)))
    (hFlow : ∀ z ∈ I ×ˢ U, fderiv ℝ F z (1, 0) =
      chartMeanCurvatureVector (fun y ↦ F (z.1, y)) e z.2)
    {ψ : ℝ × X → ℝ} (hψ : ContDiffOn ℝ 1 ψ (I ×ˢ U))
    {χ : X → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasDerivAt
      (fun s ↦ ∫ x, χ x * (ψ (s, x) * Real.sqrt (Huisken1990.chartMetric F e (s, x)).det) ∂μ)
      (∫ x, χ x * ((fderiv ℝ ψ (t, x) (1, 0) -
        ψ (t, x) * ‖chartMeanCurvatureVector (fun y ↦ F (t, y)) e x‖ ^ 2) *
        Real.sqrt (Huisken1990.chartMetric F e (t, x)).det) ∂μ) t := by
  let K := tsupport χ
  let J (z : ℝ × X) := Real.sqrt (Huisken1990.chartMetric F e z).det
  let P := fun z ↦ ψ z * J z
  let dP (z : ℝ × X) := fderiv ℝ P z (1, 0)
  let A (s : ℝ) (x : X) := χ x * P (s, x)
  let dA (s : ℝ) (x : X) := χ x * dP (s, x)
  have hIU := hI.prod hU
  have hP : ContDiffOn ℝ 1 P (I ×ˢ U) :=
    hψ.mul (contDiffOn_vector_chart_area_density e hIU hF hFrame)
  have hdP : ContinuousOn dP (I ×ˢ U) :=
    (hP.continuousOn_fderiv_of_isOpen hIU le_rfl).clm_apply continuousOn_const
  have hχ0 (x : X) (hx : x ∉ K) : χ x = 0 :=
    notMem_support.mp fun hn ↦ hx (subset_tsupport χ hn)
  have hACont (s : ℝ) (hs : s ∈ I) : Continuous (A s) :=
    continuous_mul_of_tsupport_subset hU hχ
      (hP.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hs, hx⟩)) hχU
  have hdACont (s : ℝ) (hs : s ∈ I) : Continuous (dA s) :=
    continuous_mul_of_tsupport_subset hU hχ
      (hdP.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨hs, hx⟩)) hχU
  have hTime (s : ℝ) (hs : s ∈ I) (x : X) : HasDerivAt (fun r ↦ A r x) (dA s x) s := by
    by_cases hx : x ∈ K
    · have hz : (s, x) ∈ I ×ˢ U := ⟨hs, hχU hx⟩
      have hPd := (hP.differentiableOn one_ne_zero).differentiableAt (hIU.mem_nhds hz)
      have hd : HasDerivAt (fun r : ℝ ↦ P (r, x)) (dP (s, x)) s := by
        have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
        exact hPd.hasFDerivAt.comp_hasDerivAt s hLine
      exact hd.const_mul (χ x)
    · simpa only [A, dA, hχ0 x hx, zero_mul] using hasDerivAt_const s (0 : ℝ)
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  let B := Metric.closedBall t (ε / 2)
  have hBI : B ⊆ I := (Metric.closedBall_subset_ball (by linarith)).trans hεI
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBK : B ×ˢ K ⊆ I ×ˢ U := Set.prod_mono hBI hχU
  have hdAK : ContinuousOn (fun z : ℝ × X ↦ χ z.2 * dP z) (B ×ˢ K) :=
    (hχ.comp continuous_snd).continuousOn.mul (hdP.mono hBK)
  obtain ⟨C₀, hC₀⟩ := (hB.prod hχc).exists_bound_of_continuousOn hdAK
  let bound : X → ℝ := K.indicator (fun _ ↦ max 0 C₀)
  have hK : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  have hBoundInt : Integrable bound μ := by
    rw [show bound = K.indicator (fun _ : X ↦ max 0 C₀) from rfl, integrable_indicator_iff hK]
    exact integrableOn_const (hχc.measure_lt_top.ne)
  have hBound : ∀ x s, s ∈ B → ‖dA s x‖ ≤ bound x := by
    intro x s hs
    by_cases hx : x ∈ K
    · change ‖dA s x‖ ≤ K.indicator (fun _ ↦ max 0 C₀) x
      rw [indicator_of_mem hx]
      exact (hC₀ (s, x) ⟨hs, hx⟩).trans (le_max_right _ _)
    · simp only [dA, hχ0 x hx, zero_mul, norm_zero, bound, indicator_of_notMem hx, le_refl]
  have hN : ∀ᶠ s in 𝓝 t, s ∈ B := Metric.closedBall_mem_nhds _ (by positivity)
  have hIntegrable : Integrable (A t) μ :=
    (hACont t ht).integrable_of_hasCompactSupport hχc.mul_right
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := A) (F' := dA) (bound := bound) hN
    (hN.mono fun s hs ↦ (hACont s (hBI hs)).aestronglyMeasurable) hIntegrable
    ((hdACont t ht).aestronglyMeasurable)
    (Eventually.of_forall fun x s hs ↦ hBound x s hs) hBoundInt
    (Eventually.of_forall fun x s hs ↦ hTime s (hBI hs) x)).2
  refine hIntegral.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · have hxU := hχU hx
    have hFx := (hF (t, x) ⟨ht, hxU⟩).contDiffAt (hIU.mem_nhds ⟨ht, hxU⟩)
    have hFlow' : ∀ᶠ y in 𝓝 x,
        fderiv ℝ F (t, y) (1, 0) = chartMeanCurvatureVector (fun z ↦ F (t, z)) e y :=
      (hU.eventually_mem hxU).mono fun y hy ↦ hFlow (t, y) ⟨ht, hy⟩
    have hJ := hasDerivAt_chartArea_of_vector_mcf e hFx (hFrame (t, x) ⟨ht, hxU⟩) hFlow'
    have hψD : HasDerivAt (fun s : ℝ ↦ ψ (s, x)) (fderiv ℝ ψ (t, x) (1, 0)) t := by
      have hLine : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hψ.differentiableOn one_ne_zero).differentiableAt
        (hIU.mem_nhds ⟨ht, hxU⟩)).hasFDerivAt.comp_hasDerivAt t hLine
    have hZ := (hTime t ht x).unique ((hψD.fun_mul hJ).const_mul (χ x))
    rw [hZ]
    ring
  · simp only [dA, hχ0 x hx, zero_mul]

end LeanGeometry.Ilmanen1995
