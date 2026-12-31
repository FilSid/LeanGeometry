module

import LeanGeometry.Geometry.Complex.ReflectionPower
import Mathlib.Util.AssertNoSorry

open LeanGeometry Complex Set
open scoped ContDiff

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
local notation "K" => (linearFixingSubgroup ρ D)
local notation "r" => (Nat.card K)

example (z : E) : ContDiff ℂ ω B.normalPower ∧
    B.e (B.normalPower z) = ((B.e z).1 ^ r, (B.e z).2) :=
  ⟨B.contDiff_normalPower, B.map_normalPower z⟩

variable [Finite H]

example : IsProperMap B.normalPower := B.isProperMap_normalPower

example {U : Set E} (ho : IsOpen U) (hi : ∀ (g : K) (z : E), z ∈ U → ρ g.val z ∈ U)
    (z w : E) :
    IsOpen (B.normalPower '' U) ∧ B.normalPower ⁻¹' (B.normalPower '' U) = U ∧
      (B.normalPower z = B.normalPower w ↔ ∃ g : K, ρ g.val z = w) :=
  ⟨B.isOpenMap_normalPower _ ho, B.preimage_image_normalPower hi, B.normalPower_eq_iff z w⟩

example [FiniteDimensional ℂ E] {z : E} (hz : (B.e z).1 ≠ 0) :
    (fderiv ℂ B.normalPower z).toLinearMap.det = r * (B.e z).1 ^ (r - 1) ∧
    Real.log (normSq (fderiv ℂ B.normalPower z).toLinearMap.det) =
      Real.log ((r : ℝ) ^ 2) +
        (1 - 1 / (r : ℝ)) * Real.log (normSq (B.e (B.normalPower z)).1) :=
  ⟨B.det_fderiv_normalPower z, B.log_normSq_det_fderiv_normalPower hz⟩

assert_no_sorry LeanGeometry.ReflectionCoordinates.normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.map_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.contDiff_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.isOpenMap_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.isProperMap_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.normalPower_eq_iff
assert_no_sorry LeanGeometry.ReflectionCoordinates.preimage_image_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.det_fderiv_normalPower
assert_no_sorry LeanGeometry.ReflectionCoordinates.log_normSq_det_fderiv_normalPower
