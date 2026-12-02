module

public import Mathlib.Data.Int.Init

namespace LeanGeometry

/-- Moving a lattice point one step right and then one step left returns the original point. -/
public theorem undoUnitHorizontalTranslation (p : ℤ × ℤ) :
    (Int.pred (Int.succ p.1), p.2) = p := by
  rw [Int.pred_succ]

end LeanGeometry

#print axioms LeanGeometry.undoUnitHorizontalTranslation
