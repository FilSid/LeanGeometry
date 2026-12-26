module

public import LeanGeometry.MeanCurvatureFlow.Brakke.Basic

/-! # Whole-space tests for the local Brakke inequality -/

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

end LeanGeometry.Compat
