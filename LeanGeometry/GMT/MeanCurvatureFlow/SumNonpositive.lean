module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Nonpositivity of a finite sum of compactly supported chart integrals -/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open MeasureTheory

/-- A vanishing finite sum remains nonpositive after subtracting a nonnegative
term in each compactly supported chart. -/
public theorem sum_integrals_sub_nonpos {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (χ b q : ι → X → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (hb : ∀ i, Continuous (b i))
    (hq : ∀ i, Continuous (q i)) (hχ0 : ∀ i x, 0 ≤ χ i x) (hq0 : ∀ i x, 0 ≤ q i x)
    (hzero : ∑ i, ∫ x, χ i x * b i x ∂μ = 0) :
    ∑ i, ∫ x, χ i x * (b i x - q i x) ∂μ ≤ 0 := by
  classical
  have hbi (i : ι) : Integrable (fun x ↦ χ i x * b i x) μ :=
    ((hχ i).mul (hb i)).integrable_of_hasCompactSupport (hχc i).mul_right
  have hqi (i : ι) : Integrable (fun x ↦ χ i x * q i x) μ :=
    ((hχ i).mul (hq i)).integrable_of_hasCompactSupport (hχc i).mul_right
  have heach (i : ι) : (∫ x, χ i x * (b i x - q i x) ∂μ) =
      (∫ x, χ i x * b i x ∂μ) - (∫ x, χ i x * q i x ∂μ) := by
    simp_rw [mul_sub]
    exact integral_sub (hbi i) (hqi i)
  simp_rw [heach, Finset.sum_sub_distrib, hzero, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun x ↦ mul_nonneg (hχ0 i x) (hq0 i x))

/-- A finite sum of compactly supported continuous integrands is nonpositive
when each term is bounded by a corresponding term whose integrals sum to zero. -/
public theorem sum_integral_nonpos_of_pointwise_le {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f g : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hfc : ∀ i, HasCompactSupport (f i)) (hgc : ∀ i, HasCompactSupport (g i))
    (hle : ∀ i x, f i x ≤ g i x) (hzero : ∑ i, ∫ x, g i x ∂μ = 0) :
    (∑ i, ∫ x, f i x ∂μ) ≤ 0 := by
  rw [← hzero]
  exact Finset.sum_le_sum fun i _ ↦ integral_mono
    ((hf i).integrable_of_hasCompactSupport (hfc i))
    ((hg i).integrable_of_hasCompactSupport (hgc i)) (hle i)

end LeanGeometry.GMT.MeanCurvatureFlow
