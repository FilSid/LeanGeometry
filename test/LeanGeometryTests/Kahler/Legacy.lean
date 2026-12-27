module

import LeanGeometry.KahlerRicciFlow.LegacyIntegration
import LeanGeometry.KahlerRicciFlow.LegacyLecture
import Mathlib.Util.AssertNoSorry

/-! A module client sees the public names. The independent client also inspects the bodies. -/

example (n : ℕ) : Finite (Fin n) := KAWA.Legacy.canonicalCenterBasis.proof_1 n

example {n : ℕ} : Module.Finite ℝ (WithLp 2 (Fin n → ℂ)) :=
  KAWA.Legacy.mixedPowerIntegral.proof_4

assert_no_sorry KAWA.Legacy.canonicalCenterBasis.proof_1
assert_no_sorry KAWA.Legacy.mixedPowerIntegral.proof_4
assert_no_sorry KAWA.Legacy.PositiveVolume.sizeOf1
assert_no_sorry KAWA.Legacy.PositiveTopForm.sizeOf1
