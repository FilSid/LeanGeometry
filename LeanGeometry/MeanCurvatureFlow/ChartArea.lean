module

public import LeanGeometry.Geometry.Submanifold.Variation.VectorTransport
import all LeanGeometry.Geometry.Submanifold.Variation.Chart

/-! # Area evolution under the vector mean curvature equation

The material velocity here equals the full mean curvature vector. The
general normal-velocity equation also allows tangential reparametrization.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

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
  have hTime := GMT.MeanCurvatureFlow.hasDerivAt_integral_chartArea_of_vector_velocity
    μ e hI hU ht hF hFrame hψ hχ hχc hχU
  refine hTime.congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport χ
  · have hxU := hχU hx
    have hFx := (hF (t, x) ⟨ht, hxU⟩).contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hxU⟩)
    have hFlow' : ∀ᶠ y in 𝓝 x,
        fderiv ℝ F (t, y) (1, 0) = chartMeanCurvatureVector (fun z ↦ F (t, z)) e y :=
      (hU.eventually_mem hxU).mono fun y hy ↦ hFlow (t, y) ⟨ht, hy⟩
    have hVel := hasDerivAt_chartArea_of_vector_velocity e hFx (hFrame (t, x) ⟨ht, hxU⟩)
    have hMcf := hasDerivAt_chartArea_of_vector_mcf e hFx (hFrame (t, x) ⟨ht, hxU⟩) hFlow'
    have hDiv := hVel.unique hMcf
    simp only [add_mul, sub_mul, mul_assoc]
    rw [mul_comm (chartTangentDivergence _ _ _ _), hDiv]
    ring
  · have hzero : χ x = 0 := notMem_support.mp fun hn ↦ hx (subset_tsupport χ hn)
    rw [hzero, zero_mul, zero_mul]

end LeanGeometry.Ilmanen1995
