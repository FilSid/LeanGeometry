module

public import LeanGeometry.Ilmanen1995.OpenBoundaryArclength
public import LeanGeometry.Ilmanen1995.BoundaryPeriodEdges
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Signed curvature on open arclength pieces -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

/-- A finite partition into genuine arclength arcs transfers the actual
signed edge density to the material slice. The endpoints need no
curvature convention because they have zero length measure. -/
public theorem integral_geodesicCurvature_eq_sum_open_edge_density
    {M E ι : Type*} [MeasurableSpace M] [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (slice : Measure M) (F : M → E)
    (c : ι → ℝ → M) (a b : ι → ℝ) (hc : ∀ i, Measurable (c i))
    (hab : ∀ i, a i ≤ b i)
    (hArc : slice = Measure.sum fun i ↦ ((volume.restrict (Ioo (a i) (b i))).withDensity
      (fun s ↦ ENNReal.ofReal ‖deriv (F ∘ c i) s‖)).map (c i))
    (n : ι → ℝ → E) (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ i t, t ∈ Ioo (a i) (b i) →
      kg (c i t) = geodesicCurvature (F ∘ c i) (n i) t)
    (hInt : ∀ i, IntervalIntegrable (signedGeodesicEdgeDensity (F ∘ c i) (n i)) volume (a i) (b i)) :
    Integrable kg slice ∧
      (∑ i, ∫ t in (a i)..(b i), signedGeodesicEdgeDensity (F ∘ c i) (n i) t) =
        ∫ x, kg x ∂slice := by
  classical
  borelize E
  let speed (i : ι) (t : ℝ) := ENNReal.ofReal ‖deriv (F ∘ c i) t‖
  let μ (i : ι) := volume.restrict (Ioo (a i) (b i))
  let ν (i : ι) := ((μ i).withDensity (speed i)).map (c i)
  have hD (i : ι) : Measurable (speed i) := (measurable_deriv _).norm.ennreal_ofReal
  have hFinite (i : ι) : ∀ᵐ t ∂μ i, speed i t < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hAgree (i : ι) : signedGeodesicEdgeDensity (F ∘ c i) (n i) =ᵐ[μ i]
      fun t ↦ (speed i t).toReal • kg (c i t) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioo : MeasurableSet (Ioo (a i) (b i)))] with t ht
    rw [hRead i t ht, signedGeodesicEdgeDensity, show (speed i t).toReal =
      ‖deriv (F ∘ c i) t‖ from ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul, mul_comm]
  have hPiece (i : ι) : Integrable kg (ν i) := by
    change Integrable kg (((μ i).withDensity (speed i)).map (c i))
    rw [integrable_map_measure hkg.aestronglyMeasurable (hc i).aemeasurable,
      integrable_withDensity_iff_integrable_smul' (hD i) (hFinite i)]
    have hInterval : IntegrableOn (signedGeodesicEdgeDensity (F ∘ c i) (n i))
        (Ioc (a i) (b i)) volume := by
      simpa only [uIoc_of_le (hab i)] using (hInt i).1
    exact (hInterval.mono_set Ioo_subset_Ioc_self).congr (hAgree i)
  have hAll : Integrable kg slice := by
    rw [hArc]
    exact integrable_sum_measure hPiece (hasSum_fintype _).summable
  refine ⟨hAll,?_⟩
  rw [hArc,integral_sum_measure (hArc ▸ hAll),tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ∫ x, kg x ∂ν i
  rw [show ν i = ((μ i).withDensity (speed i)).map (c i) from rfl,
    integral_map (hc i).aemeasurable hkg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (hD i) (hFinite i),
    intervalIntegral.integral_of_le (hab i)]
  calc
    (∫ t in Ioc (a i) (b i), signedGeodesicEdgeDensity (F ∘ c i) (n i) t) =
        ∫ t in Ioo (a i) (b i), signedGeodesicEdgeDensity (F ∘ c i) (n i) t := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ = ∫ t, (speed i t).toReal • kg (c i t) ∂μ i := integral_congr_ae (hAgree i)

end LeanGeometry.Ilmanen1995
