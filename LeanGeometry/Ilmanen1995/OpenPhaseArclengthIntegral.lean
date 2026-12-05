module

public import LeanGeometry.Ilmanen1995.OpenBoundaryArclength
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace LeanGeometry.Ilmanen1995

open Function MeasureTheory Set
open scoped ENNReal

/-- Integrable material weight pulls back to the integrable speed-weighted
density on each open phase arc. Its integral equals the finite sum of
the corresponding ordinary interval integrals. -/
public theorem integral_sum_open_phase_arclength
    {M E ι : Type*} [MeasurableSpace M] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (slice : Measure M) (F : M → E)
    (c : ι → ℝ → M) (hc : ∀ i, Measurable (c i))
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal ‖deriv (F ∘ c i) t‖)).map (c i))
    (κ : M → ℝ) (hκ : Measurable κ) (hκInt : Integrable κ slice) :
    (∀ i, IntervalIntegrable (fun t ↦ κ (c i t) * ‖deriv (F ∘ c i) t‖) volume 0 1) ∧
      (∫ x, κ x ∂slice) = ∑ i, ∫ t in (0 : ℝ)..1, κ (c i t) * ‖deriv (F ∘ c i) t‖ := by
  classical
  borelize E
  let speed (i : ι) (t : ℝ) := ENNReal.ofReal ‖deriv (F ∘ c i) t‖
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν (i : ι) := (μ.withDensity (speed i)).map (c i)
  have hD (i : ι) : Measurable (speed i) := (measurable_deriv _).norm.ennreal_ofReal
  have hFinite (i : ι) : ∀ᵐ t ∂μ, speed i t < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hPiece (i : ι) : Integrable κ (ν i) := (hArc ▸ hκInt).mono_measure (Measure.le_sum ν i)
  refine ⟨fun i ↦ ?_,?_⟩
  · have hi := hPiece i
    change Integrable κ ((μ.withDensity (speed i)).map (c i)) at hi
    rw [integrable_map_measure hκ.aestronglyMeasurable (hc i).aemeasurable,
      integrable_withDensity_iff_integrable_smul' (hD i) (hFinite i)] at hi
    rw [intervalIntegrable_iff,uIoc_of_le zero_le_one,← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    change Integrable (fun t ↦ κ (c i t) * ‖deriv (F ∘ c i) t‖) μ
    simpa only [speed,comp_apply,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,mul_comm] using hi
  rw [hArc,integral_sum_measure (hArc ▸ hκInt),tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  change (∫ x, κ x ∂(μ.withDensity (speed i)).map (c i)) = _
  rw [integral_map (hc i).aemeasurable hκ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hD i) (hFinite i),
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simp only [μ,speed,ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,mul_comm]

end LeanGeometry.Ilmanen1995
