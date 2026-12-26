module

import LeanGeometry.Imports.GMT
import Mathlib.Util.AssertNoSorry

section DistinctSets

open PDE MeasureTheory
open scoped ENNReal Pointwise

-- The quantifiers allow unequal, disconnected and null compact sets.
example {d : ℕ} (hd : 0 < d) (A B : Set (Vec d)) (hA : IsCompact A)
    (hB : IsCompact B) (ha : A.Nonempty) (hb : B.Nonempty) :
    volume A ^ ((1 : ℝ) / d) + volume B ^ ((1 : ℝ) / d) ≤
      volume (A + B) ^ ((1 : ℝ) / d) :=
  brunn_minkowski d hd A B hA hB ha hb

example (x y z : Vec 2) :
    volume ({x} : Set (Vec 2)) ^ ((1 : ℝ) / 2) +
      volume ({y, z} : Set (Vec 2)) ^ ((1 : ℝ) / 2) ≤
    volume (({x} : Set (Vec 2)) + {y, z}) ^ ((1 : ℝ) / 2) := by
  simpa using brunn_minkowski 2 (by decide) {x} {y, z} isCompact_singleton
    (isCompact_singleton.insert _) (Set.singleton_nonempty _) (Set.insert_nonempty _ _)

end DistinctSets

-- Check the full retained public API, including declarations used only by external clients.
assert_no_sorry PDE.BrunnMinkowskiProof.brunn_minkowski_pos
assert_no_sorry PDE.BrunnMinkowskiProof.inv_pow_mul
assert_no_sorry PDE.BrunnMinkowskiProof.result
assert_no_sorry PDE.BrunnMinkowskiProof.volume_le_add_left
assert_no_sorry PDE.BrunnMinkowskiProof.volume_le_add_right
assert_no_sorry PDE.PrekopaLeindlerProof.ennreal_vec
assert_no_sorry PDE.PrekopaLeindlerProof.lintegral_Ioi_indicator_lt
assert_no_sorry PDE.PrekopaLeindlerProof.lintegral_eq_lintegral_meas_lt
assert_no_sorry PDE.PrekopaLeindlerProof.lintegral_eq_lintegral_volume_lt
assert_no_sorry PDE.PrekopaLeindlerProof.measurable_tail
assert_no_sorry PDE.PrekopaLeindlerProof.normalized_oneDim
assert_no_sorry PDE.PrekopaLeindlerProof.oneDim
assert_no_sorry PDE.PrekopaLeindlerProof.oneDim_bounded
assert_no_sorry PDE.PrekopaLeindlerProof.rpow_mul_rpow_le
assert_no_sorry PDE.PrekopaLeindlerProof.splitting_symm_combo
assert_no_sorry PDE.PrekopaLeindlerProof.superlevel_subset
assert_no_sorry PDE.PrekopaLeindlerProof.tendsto_lintegral_truncate
assert_no_sorry PDE.PrekopaLeindlerProof.volume_add_compact
assert_no_sorry PDE.PrekopaLeindlerProof.volume_add_measurable
assert_no_sorry PDE.PrekopaLeindlerProof.volume_smul_add_smul
assert_no_sorry PDE.brunn_minkowski
