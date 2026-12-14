module

public import LeanGeometry.Ilmanen1995.ParabolicDefectEnergy
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.WithDensity

/-! # The rescaled space-time material measure on actual cylinders -/

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

variable {M : Type*} [MeasurableSpace M]

/-- The moving material area of the zoom as an s-finite measure kernel.
Time is reindexed by the parabolic affine map and area is multiplied by
the two-dimensional spatial Jacobian. -/
public noncomputable def parabolicMaterialKernel (s scale : ℝ) (μ : Kernel ℝ M)
    [IsSFiniteKernel μ] : Kernel ℝ M :=
  (μ.comap (fun t ↦ s + scale ^ 2 * t) (by fun_prop)).withDensity
    (fun _ _ ↦ ENNReal.ofReal (scale⁻¹ ^ 2))

public instance instIsSFiniteKernelParabolicMaterialKernel (s scale : ℝ) (μ : Kernel ℝ M)
    [IsSFiniteKernel μ] : IsSFiniteKernel (parabolicMaterialKernel s scale μ) := by
  unfold parabolicMaterialKernel
  exact Kernel.IsSFiniteKernel.withDensity _ (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- The kernel's time slice equals the actual rescaled material area
used in the defect estimate. -/
public theorem parabolicMaterialKernel_apply (s scale : ℝ) (μ : Kernel ℝ M)
    [IsSFiniteKernel μ] (t : ℝ) :
    parabolicMaterialKernel s scale μ t = parabolicMaterialMeasure s scale (fun u ↦ μ u) t := by
  unfold parabolicMaterialKernel parabolicMaterialMeasure
  rw [Kernel.withDensity_apply _ (show Measurable (fun _ : ℝ × M ↦ ENNReal.ofReal (scale⁻¹ ^ 2))
    from measurable_const), withDensity_const, Kernel.comap_apply]

/-- The iterated defect energy equals the integral over the physical
closed-time, open-space cylinder for the actual rescaled material
space-time measure. The ball is imposed on the immersion, preserving the
contribution of every material sheet. -/
public theorem parabolicDefectBallEnergy_eq_lintegral_cylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (y : E) (s scale a b R : ℝ) (F : ℝ × M → E) (hF : Measurable F)
    (μ : Kernel ℝ M) [IsSFiniteKernel μ] (δ : ℝ × M → ℝ) (hδ : Measurable δ) :
    parabolicDefectBallEnergy y s scale F (fun u ↦ μ u) δ a b R =
      ∫⁻ z in {z | z.1 ∈ Icc a b ∧ parabolicMaterialPosition y s scale F z ∈ Metric.ball 0 R},
        ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ z)
          ∂((volume : Measure ℝ) ⊗ₘ parabolicMaterialKernel s scale μ) := by
  let G := parabolicMaterialPosition y s scale F
  let ν := parabolicMaterialKernel s scale μ
  let f (z : ℝ × M) := ENNReal.ofReal (parabolicMaterialSquaredDefect s scale δ z)
  let K := G ⁻¹' Metric.ball 0 R
  let C := Prod.fst ⁻¹' Icc a b ∩ K
  have hTime : Measurable (fun z : ℝ × M ↦ (s + scale ^ 2 * z.1,z.2)) := by fun_prop
  have hG : Measurable G := by
    change Measurable (scale⁻¹ • (fun z : ℝ × M ↦ F (s + scale ^ 2*z.1,z.2) - y))
    exact ((hF.comp hTime).sub_const y).const_smul scale⁻¹
  have hf : Measurable f := by
    unfold f parabolicMaterialSquaredDefect
    exact (measurable_const.mul (hδ.comp hTime)).ennreal_ofReal
  have hK : MeasurableSet K := hG Metric.isOpen_ball.measurableSet
  have hC : MeasurableSet C := (measurable_fst measurableSet_Icc).inter hK
  have hKSlice (t : ℝ) : MeasurableSet {x | G (t,x) ∈ Metric.ball 0 R} :=
    (measurable_const.prodMk measurable_id) hK
  rw [parabolicDefectBallEnergy_eq_Icc]
  change (∫⁻ t in Icc a b, ∫⁻ x in {x | G (t,x) ∈ Metric.ball 0 R},
    f (t,x) ∂(parabolicMaterialMeasure s scale (fun u ↦ μ u) t)) =
      ∫⁻ z in C, f z ∂((volume : Measure ℝ) ⊗ₘ ν)
  simp_rw [← parabolicMaterialKernel_apply]
  rw [← lintegral_indicator hC, Measure.lintegral_compProd (hf.indicator hC),
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Icc a b
  · rw [indicator_of_mem ht, ← lintegral_indicator (hKSlice t)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ {x | G (t,x) ∈ Metric.ball 0 R}
    · rw [indicator_of_mem hx, indicator_of_mem (show (t,x) ∈ C from ⟨ht,hx⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show (t,x) ∉ C from fun hz ↦ hx hz.2)]
  · rw [indicator_of_notMem ht, ← lintegral_zero_fun]
    exact lintegral_congr fun x ↦
      (indicator_of_notMem (show (t,x) ∉ C from fun hz ↦ ht hz.1) f).symm

end LeanGeometry.Ilmanen1995
