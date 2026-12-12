module

public import LeanGeometry.GMT.QValued.DLSSingularInduction

/-! # The singular set in all dimensions

The relative closedness in DLS Theorem 0.11 also covers the line. Only
the two additional conclusions restrict the dimension of the domain.
-/

public section
namespace LeanGeometry.QValued
open TopologicalSpace Set
open scoped ENNReal

/-- DLS Theorem 0.11, with the dimension restrictions inside the conclusion. -/
theorem dls_theorem_0_11_all {m n Q : ℕ} [NeZero n] [NeZero Q]
    {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q} (hmin : IsDirMinimizing Ω f) :
    IsClosed ((Subtype.val : Ω → Source m) ⁻¹' dlsSingularSet Ω f) ∧
      (m = 2 → (dlsSingularSet Ω f).Countable) ∧
      (3 ≤ m → dimH (dlsSingularSet Ω f) ≤ (m:ℝ≥0∞) - 2) := by
  refine ⟨dls_singularSet_relatively_closed _ _,?_,?_⟩
  · rintro rfl
    exact (dls_theorem_0_11_planar hmin).2
  intro hm
  let : NeZero m := ⟨by omega⟩
  exact (dls_theorem_0_11 (by omega) hmin).2.2

end LeanGeometry.QValued
