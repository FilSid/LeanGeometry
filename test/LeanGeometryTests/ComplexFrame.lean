module

import LeanGeometry.Bridges.Kahler.ComplexFrame
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Complex Matrix

namespace Kahler

open Module MeasureTheory

example (n : ℕ) :
    (complexFrameBasis n).addHaar = (volume : Measure (Fin n → ℂ)) :=
  complexFrameBasis_addHaar n

example (n : ℕ) : volume (parallelepiped (complexFrame n)) = 1 := by
  rw [← complexFrameBasis_addHaar n, ← coe_complexFrameBasis n]
  exact (complexFrameBasis n).addHaar_self

assert_no_sorry complexFrameBasis_addHaar

end Kahler

namespace ReflectionCoordinates

open Kahler

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (B : ReflectionCoordinates ρ D) (a : D ≃L[ℂ] (Fin m → ℂ))
local notation "E" => (Fin (m + 1) → ℂ)

example :
    let u := B.e.symm (1, 0)
    let v := B.e.symm (I, 0)
    let t := fun i ↦ (a.symm (complexFrame m i) : E)
    (B.e u).1 = 1 ∧ (B.e v).1 = I ∧ (∀ i, (B.e (t i)).1 = 0) ∧
      (B.normalCoordEquiv a).symm ∘ complexFrame (m + 1) ∘
        Fin.cast (show m + m + 2 = (m + 1) + (m + 1) by omega) =
        vecCons u (vecCons v t) :=
  B.normalCoordEquiv_symm_complexFrame a

example (n : ℕ) : LinearIndependent ℝ (complexFrame n) := by
  rw [← coe_complexFrameBasis]
  exact (complexFrameBasis n).linearIndependent

assert_no_sorry complexFrame
assert_no_sorry complexFrame_succ
assert_no_sorry complexFrameBasis
assert_no_sorry coe_complexFrameBasis
assert_no_sorry normalCoordEquiv_symm_complexFrame

end ReflectionCoordinates

end LeanGeometry
