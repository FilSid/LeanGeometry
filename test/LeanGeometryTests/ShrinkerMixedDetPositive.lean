module

import LeanGeometry.Geometry.Kahler.MixedDetPositive
import Mathlib.Util.AssertNoSorry

/-! # Reality and nonnegativity of the mixed density -/

open LeanGeometry.Kahler Matrix
open scoped ComplexOrder

example {n : ℕ} {A : Fin n → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i, (A i).PosSemidef) :
    0 ≤ (mixedDet A).re ∧ (mixedDet A).im = 0 := by
  simpa [Complex.le_def, eq_comm] using mixedDet_nonneg h

assert_no_sorry LeanGeometry.Kahler.mixedDet_nonneg
