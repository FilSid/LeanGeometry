module

public import LeanGeometry.Compat.Varifold.Integral
public import LeanGeometry.Compat.Varifold.FirstVariation
public import LeanGeometry.MeanCurvatureFlow.Brakke.Integral

/-! # Comparing the whole-space case with PaperLib

The implication uses PaperLib's weight formulation. A global test has a
compact spatial projection on every slab. Restricting the local theorem to
the whole space avoids introducing any first variation on a spatial boundary.
-/

namespace LeanGeometry.Compat

open MeasureTheory Set MeanCurvatureFlow.Brakke
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A global nonnegative test is admissible on every whole-space slab. -/
public theorem isTestOn_univ {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hn : ∀ p, 0 ≤ φ p) (a b : ℝ) : IsTestOn univ a b φ := by
  refine ⟨fun p _ ↦ ⟨hφ.contDiffAt, hn p⟩,
    Prod.fst '' tsupport φ, hc.isCompact.image continuous_fst, subset_univ _, ?_⟩
  intro t _ x _ hx
  exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨(x, t), h, rfl⟩)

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
