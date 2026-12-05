module

public import LeanGeometry.Ilmanen1995.VectorFirstVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Cutoff first variation for a material vector field

The vector field is defined on the parameter domain, so this result also applies
when a parametrized immersion has self-intersections or tangential velocity.
-/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology
open Huisken1990 (chartGradient contDiffAt_dualTangent dualTangent surfaceDensity)
open Ilmanen1995 (chartDivergence_vector chartTangentDivergence chartMeanCurvatureVector)
variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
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

/-- A compactly supported chart cutoff gives the integrated first variation for
an arbitrary smooth material field. The density and mean curvature vector are
computed from the immersion. -/
public theorem firstVariation_material_with_cutoff [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
    (e : ι → X) {U : Set X} (hU : IsOpen U) {F : X → E} {Y : X → E}
    (hF : ContDiffOn ℝ 2 F U) (hY : ContDiffOn ℝ 1 Y U)
    (hframe : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ fderiv ℝ F x (e i)))
    {χ : X → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    (∫ x, χ x * (surfaceDensity F e x *
      (chartTangentDivergence F e Y x + ⟪chartMeanCurvatureVector F e x, Y x⟫_ℝ)) ∂μ) =
      -(∫ x, surfaceDensity F e x * ⟪chartGradient F e χ x, Y x⟫_ℝ ∂μ) := by
  let B (i : ι) (x : X) := surfaceDensity F e x *
    ⟪dualTangent (fun j ↦ fderiv ℝ F x (e j)) i, Y x⟫_ℝ
  have hB (i : ι) : ContDiffOn ℝ 1 (B i) U := by
    intro x hx
    have hFx := (hF x hx).contDiffAt (hU.mem_nhds hx)
    have hYx := (hY x hx).contDiffAt (hU.mem_nhds hx)
    let v (j : ι) (y : X) := fderiv ℝ F y (e j)
    have hv (j : ι) : ContDiffAt ℝ 1 (v j) x :=
      (hFx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hg (a b : ι) : ContDiffAt ℝ 1 (fun y ↦ Matrix.gram ℝ (fun j ↦ v j y) a b) x :=
      (hv a).inner ℝ (hv b)
    let D : (ι → ℝ) [⋀^ι]→L[ℝ] ℝ :=
      { Matrix.detRowAlternating with cont := continuous_id.matrix_det }
    have hm : ContDiffAt ℝ 1 (fun y i j ↦ Matrix.gram ℝ (fun k ↦ v k y) i j) x :=
      contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hg i j
    have hDet : ContDiffAt ℝ 1 (fun y ↦ (Matrix.gram ℝ (fun k ↦ v k y)).det) x :=
      D.1.contDiff.contDiffAt.comp x hm
    have hJ := hDet.sqrt (Matrix.posDef_gram_of_linearIndependent (hframe x hx)).det_pos.ne'
    exact (hJ.mul ((contDiffAt_dualTangent hv (hframe x hx) i).inner ℝ hYx)).contDiffWithinAt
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
        have hYx := ((hY x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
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


end LeanGeometry.GMT.MeanCurvatureFlow
