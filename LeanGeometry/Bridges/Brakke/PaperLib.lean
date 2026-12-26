module

public import LeanGeometry.Bridges.Varifold.Integral
public import LeanGeometry.Bridges.Varifold.FirstVariation
public import LeanGeometry.MeanCurvatureFlow.Brakke.Integral
import LeanGeometry.MeanCurvatureFlow.Brakke.WholeSpace

/-! # Comparing the whole-space case with PaperLib

The implication uses PaperLib's weight formulation. A global test has a
compact spatial projection on every slab. Restricting the local theorem to
the whole space avoids introducing any first variation on a spatial boundary.
-/

namespace LeanGeometry.Compat

open MeasureTheory Set MeanCurvatureFlow.Brakke
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every local integral hypersurface Brakke flow with domain the whole
ambient space satisfies PaperLib's integral Brakke flow predicate. -/
public theorem toPaperLib_brakke [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {I : Set ℝ} {μ : ℝ → Measure E}
    (h : MeanCurvatureFlow.Brakke.IsIntegralBrakkeFlowOn m univ I μ) :
    MeasureTheory.IsIntegralBrakkeFlowOn m I μ := by
  obtain ⟨V, H, h⟩ := h
  rw [MeasureTheory.isIntegralBrakkeFlowOn_iff]
  refine ⟨?_, fun t ↦ toPaperLib (V t), H, ?_, ?_, ?_⟩
  · intro t ht
    have : IsFiniteMeasureOnCompacts (μ t) :=
      ⟨fun K hK ↦ h.finite ht hK (subset_univ K)⟩
    infer_instance
  · filter_upwards [h.slices] with t ht
    exact ⟨toPaperLib_integral h.positive ht.1,
      ht.2.1.trans (toPaperLib_weight _).symm, toPaperLib_curvature ht.2.2⟩
  · exact fun _ _ hab K hK ↦ h.mass_energy_lt_top hab hK (subset_univ K)
  · intro a b hab hi φ hφ hc hn
    exact (h.test a b hab hi φ (isTestOn_univ hφ hc hn a b)).2.2.2.2

end LeanGeometry.Compat
