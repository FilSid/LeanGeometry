module

public import LeanGeometry.Ilmanen1995.ParabolicCurvatureBallEnergy
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Nonnegative material curvature energy as a measurable time function -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E]

/-- Nonnegative curvature energy over the open physical ball. It is
defined on every time, including those at which the integral is infinite. -/
@[expose] public noncomputable def materialCurvatureBallLIntegral
    (F : ℝ × M → E) (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ) (y : E) (r s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in (fun x ↦ F (s,x)) ⁻¹' Metric.ball y r, ENNReal.ofReal (A₂ (s,x)) ∂(μ s)

/-- In two material dimensions the curvature and spatial area factors
cancel. This nonnegative integrand observes the exact physical ball and
time of a parabolic zoom. -/
@[expose] public noncomputable def parabolicMaterialCurvatureBallLIntegral
    (F : ℝ × M → E) (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ)
    (y : E) (T scale R t : ℝ) : ℝ≥0∞ :=
  materialCurvatureBallLIntegral F μ A₂ y (scale * R) (T + scale ^ 2 * t)

/-- Kernel integration of the joint measurable ball indicator and
curvature density gives a measurable function of original time. -/
public theorem measurable_materialCurvatureBallLIntegral
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (F : ℝ × M → E) (μ : Kernel ℝ M) [IsSFiniteKernel μ] (A₂ : ℝ × M → ℝ)
    (y : E) (r : ℝ) (hF : Measurable F) (hA : Measurable A₂) :
    Measurable (materialCurvatureBallLIntegral F μ A₂ y r) := by
  classical
  let V := F ⁻¹' Metric.ball y r
  have hV : MeasurableSet V := hF measurableSet_ball
  have h := (hA.ennreal_ofReal.indicator hV).lintegral_kernel_prod_right' (κ := μ)
  convert h using 1
  funext s
  have hVs : MeasurableSet ((fun x ↦ F (s,x)) ⁻¹' Metric.ball y r) :=
    (hF.comp measurable_prodMk_left) measurableSet_ball
  unfold materialCurvatureBallLIntegral
  rw [← lintegral_indicator hVs]
  rfl

/-- The real affine change of time preserves measurability of the
nonnegative curvature-energy integrand. -/
public theorem measurable_parabolicMaterialCurvatureBallLIntegral
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (F : ℝ × M → E) (μ : Kernel ℝ M) [IsSFiniteKernel μ] (A₂ : ℝ × M → ℝ)
    (y : E) (T scale R : ℝ) (hF : Measurable F) (hA : Measurable A₂) :
    Measurable (parabolicMaterialCurvatureBallLIntegral F μ A₂ y T scale R) :=
  (measurable_materialCurvatureBallLIntegral F μ A₂ y (scale * R) hF hA).comp
    ((continuous_const.add (continuous_const.mul continuous_id)).measurable :
      Measurable (fun t : ℝ ↦ T + scale ^ 2 * t))

/-- Nonnegative curvature energy is monotone in the observation radius
for every time, with no assumptions about finiteness or the sign of the
curvature representative. -/
public theorem parabolicMaterialCurvatureBallLIntegral_mono_radius
    (F : ℝ × M → E) (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ)
    (y : E) (T scale t : ℝ) (hScale : 0 ≤ scale) :
    Monotone (fun R ↦ parabolicMaterialCurvatureBallLIntegral F μ A₂ y T scale R t) := by
  intro R₁ R₂ hR
  exact lintegral_mono_set (preimage_mono (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hR hScale)))

/-- On an integrable slice with nonnegative curvature square, the
nonnegative curvature integrand is exactly the real energy embedded in
the extended nonnegative reals. -/
public theorem parabolicMaterialCurvatureBallLIntegral_eq_ofReal
    (F : ℝ × M → E) (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ)
    (y : E) (T scale R t : ℝ)
    (hInt : IntegrableOn (fun x ↦ A₂ (T + scale ^ 2 * t,x))
      ((fun x ↦ F (T + scale ^ 2 * t,x)) ⁻¹' Metric.ball y (scale * R))
      (μ (T + scale ^ 2 * t)))
    (hNonneg : ∀ᵐ x ∂(μ (T + scale ^ 2 * t)).restrict
      ((fun x ↦ F (T + scale ^ 2 * t,x)) ⁻¹' Metric.ball y (scale * R)),
      0 ≤ A₂ (T + scale ^ 2 * t,x)) :
    parabolicMaterialCurvatureBallLIntegral F μ A₂ y T scale R t =
      ENNReal.ofReal (parabolicMaterialCurvatureBallEnergy F μ A₂ y T scale R t) :=
  (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).symm

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ

variable [TopologicalSpace M] [ChartedSpace Plane M] [OpensMeasurableSpace M]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At a reconstructed slice with the given native chart curvature, the
nonnegative integrand is exactly its zoomed open-ball curvature measure.
The equality also preserves material multiplicity. -/
public theorem curvatureEnergyMeasure_ball_origin_parabolicZoom_eq_materialLIntegral
    (S : ProperImmersedSurfaceSlice M E)
    (F : ℝ × M → E) (μ : Kernel ℝ M) (A₂ : ℝ × M → ℝ) (y : E)
    (T : ℝ) {scale : ℝ} (hScale : 0 < scale) (R t : ℝ)
    (hPos : S.position = fun x ↦ F (T + scale ^ 2 * t,x))
    (hArea : S.area = μ (T + scale ^ 2 * t))
    (hA : ∀ i z, z ∈ (S.charts i).target →
      A₂ (T + scale ^ 2 * t,S.inverse i z) =
        chartSecondFundamentalSq (S.position ∘ S.inverse i) (Module.Basis.finTwoProd ℝ) z) :
    (S.parabolicZoom y hScale).curvatureEnergyMeasure (Metric.ball 0 R) =
      parabolicMaterialCurvatureBallLIntegral F μ A₂ y T scale R t := by
  have hCurv := S.secondFundamentalSq_eq_of_chart_formula (fun x ↦ A₂ (T + scale ^ 2 * t,x)) hA
  rw [S.curvatureEnergyMeasure_ball_origin_parabolicZoom y hScale,
    S.curvatureEnergyMeasure_apply measurableSet_ball, hCurv, hPos, hArea]
  rfl

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
