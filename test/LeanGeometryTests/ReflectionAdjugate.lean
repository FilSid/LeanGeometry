module

import LeanGeometry.Geometry.Kahler.ReflectionAdjugate
import Mathlib.Util.AssertNoSorry

/-! Test the adjugate directions, including at singular differentials. -/

open LeanGeometry KAWA Matrix
open scoped ContDiff

variable {H : Type*} [Group H]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)

example (z u : E) : B.normalAdjugate z u =
    B.e.symm ((B.e u).1, (fderiv ℂ B.normalPower z).toLinearMap.det • (B.e u).2) := rfl

example (u : E) : ContDiff ℂ ω (fun z ↦ B.normalAdjugate z u) :=
  B.contDiff_normalAdjugate u

example (z u : E) :
    fderiv ℂ B.normalPower z (B.normalAdjugate z u) =
      (fderiv ℂ B.normalPower z).toLinearMap.det • u :=
  B.fderiv_normalPower_normalAdjugate z u

end General

variable {m : ℕ} {ρ : ContRepresentation ℂ H (Fin m → ℂ)} {D : Submodule ℂ (Fin m → ℂ)}
    (B : ReflectionCoordinates ρ D)

local notation "V" => (Fin m → ℂ)

example {φ : V → ℝ} {z : V} (hφ : ContDiffAt ℝ 2 φ (B.normalPower z)) (u v : V) :
    localDDC (φ ∘ B.normalPower) z ![B.normalAdjugate z u, B.normalAdjugate z v] =
      Complex.normSq (fderiv ℂ B.normalPower z).toLinearMap.det *
        localDDC φ (B.normalPower z) ![u, v] :=
  B.localDDC_comp_normalPower hφ u v

example {φ : V → ℝ} {z : V} (hφ : ContDiffAt ℝ 2 φ (B.normalPower z))
    (hz : (fderiv ℂ B.normalPower z).toLinearMap.det = 0) (u v : V) :
    localDDC (φ ∘ B.normalPower) z ![B.normalAdjugate z u, B.normalAdjugate z v] = 0 := by
  rw [B.localDDC_comp_normalPower hφ u v, hz, map_zero, zero_mul]

assert_no_sorry LeanGeometry.ReflectionCoordinates.normalAdjugate
assert_no_sorry LeanGeometry.ReflectionCoordinates.contDiff_normalAdjugate
assert_no_sorry LeanGeometry.ReflectionCoordinates.fderiv_normalPower_normalAdjugate
assert_no_sorry LeanGeometry.ReflectionCoordinates.localDDC_comp_normalPower
