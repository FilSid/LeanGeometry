module

public import LeanGeometry.Ilmanen1995.RegularClosedMaterialPhase
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One physical edge subdivision for the two material shores -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped unitInterval

local notation "S¹" => AddCircle (1 : ℝ)

/-- Restrict the original unit parameter to the positive affine interval
of one refined subedge. -/
@[expose] public noncomputable def refinedUnitEdgeParameter {k : ℕ} (j : Fin k) (t : I) : I :=
  ⟨((j.val : ℝ) + t.val) / (k : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt j.isLt)).mpr <|
      (add_le_add_right t.property.2 _).trans (by exact_mod_cast j.isLt)⟩

/-- The reverse shore uses the reverse subedge and the reverse local
parameter. This is an equality of the actual unit parameters. -/
public theorem refinedUnitEdgeParameter_rev {k : ℕ} (j : Fin k) (t : I) :
    refinedUnitEdgeParameter j.rev (unitInterval.symm t) =
      unitInterval.symm (refinedUnitEdgeParameter j t) := by
  apply Subtype.ext
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have hval : ((j.rev.val : ℕ) : ℝ) + j.val + 1 = (k : ℝ) := by
    exact_mod_cast (show j.rev.val + j.val + 1 = k by
      rw [Fin.val_rev]
      omega)
  rw [unitInterval.coe_symm_eq]
  unfold refinedUnitEdgeParameter
  dsimp only
  rw [unitInterval.coe_symm_eq]
  field_simp
  linarith

/-- Subdivision of every actual boundary occurrence into the same
number of pieces agrees pointwise with the uniform polygon phase. -/
public theorem refinedUnitEdgeParameter_normalizedPhase {n k : ℕ}
    (i : Fin n) (j : Fin k) (t : I) :
    (((i.val : ℝ) + (refinedUnitEdgeParameter j t).val) / (n : ℝ) : ℝ) =
      ((((finProdFinEquiv (i,j)).val : ℕ) : ℝ) + t.val) / ((n*k : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  unfold refinedUnitEdgeParameter
  dsimp only
  rw [finProdFinEquiv_apply_val,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

/-- The refined original outer paths of the two banks of one physical
edge match by reversal, including at all vertices. -/
public theorem slitDirectedEdgePath_refined_reverse {Edge M : Type*}
    (path : Edge → I → M) (d : Edge × Bool) {k : ℕ} (j : Fin k) (t : I) :
    slitDirectedEdgePath path (slitDartReverse Edge d)
      (refinedUnitEdgeParameter j.rev (unitInterval.symm t)) =
      slitDirectedEdgePath path d (refinedUnitEdgeParameter j t) := by
  rw [refinedUnitEdgeParameter_rev,slitDirectedEdgePath_reverse,unitInterval.symm_symm]

end LeanGeometry.Ilmanen1995
