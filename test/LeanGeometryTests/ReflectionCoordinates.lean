module

import LeanGeometry.Geometry.Complex.ReflectionCoordinates
import Mathlib.Analysis.Complex.Circle
import Mathlib.Util.AssertNoSorry

open LeanGeometry Set MulAction

variable {m : ℕ} {H : Subgroup Circle} [Finite H]
    (ρ : ContRepresentation ℂ H (Fin m → ℂ)) (D : Submodule ℂ (Fin m → ℂ))
local notation "E" => (Fin m → ℂ)
local notation "K" => (linearFixingSubgroup ρ D)
local notation "r" => (Nat.card K)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

-- The normal character of the generic stabilizer acts via all r-th roots.
example (hi : Function.Injective ρ) (hD : D ∈ (σ).reflectingHyperplanes) :
    1 < r ∧ ∃ B : ReflectionCoordinates ρ D,
      (∀ w : D, B.e w.val = (0, w)) ∧ (∀ g : K, ∀ z : E,
        B.e (ρ g.val z) = (B.χ g • (B.e z).1, (B.e z).2)) ∧
      ∃ S : Set D, IsOpen S ∧ Dense S ∧
        ∀ w ∈ S, (σ).stabilizer w.val = K ∧ B.powerMap w.val = (0, w) := by
  obtain ⟨B⟩ := nonempty_reflectionCoordinates ρ D hi
    ((σ).finrank_quotient_of_mem_reflectingHyperplanes hD)
  obtain ⟨ho, hd⟩ := isOpen_dense_stabilizer_eq_linearFixingSubgroup ρ D
  exact ⟨one_lt_card_linearFixingSubgroup ρ D hD, B, B.map_subtype, B.map_action,
    _, ho, hd, fun w hw ↦ ⟨hw, B.powerMap_subtype w⟩⟩

example (B : ReflectionCoordinates ρ D) :
    Continuous B.powerMap ∧ IsOpenMap B.powerMap ∧
    ∀ x y, ((B.e x).1 ^ r, (B.e x).2) = ((B.e y).1 ^ r, (B.e y).2) ↔
      ∃ g : K, ρ g.val x = y :=
  ⟨B.continuous_powerMap, B.isOpenMap_powerMap, B.powerMap_eq_iff⟩

-- Restrict the given representation action to its pointwise stabilizer.
example (B : ReflectionCoordinates ρ D) :
    letI A := linearSliceAction (⟨ρ.toMonoidHom.comp (K).subtype⟩ : ContRepresentation ℂ K E)
    letI : SMul K E := A.toSMul
    ∀ U : SubMulAction K E, IsOpen (U : Set E) →
      IsOpen (B.powerMap '' (U : Set E)) ∧
      ∃ e : orbitRel.Quotient K U ≃ₜ B.powerMap '' (U : Set E),
        ∀ z : U, (e (Quotient.mk (orbitRel K U) z) : ℂ × D) =
          ((B.e z.val).1 ^ r, (B.e z.val).2) := by
  let A : MulAction K E := linearSliceAction (⟨ρ.toMonoidHom.comp (K).subtype⟩ : ContRepresentation ℂ K E)
  let : SMul K E := A.toSMul
  exact B.exists_quotient_homeomorph (fun _ _ ↦ rfl)

assert_no_sorry LeanGeometry.ReflectionCoordinates
assert_no_sorry LeanGeometry.ReflectionCoordinates.e
assert_no_sorry LeanGeometry.ReflectionCoordinates.χ
assert_no_sorry LeanGeometry.ReflectionCoordinates.map_subtype
assert_no_sorry LeanGeometry.ReflectionCoordinates.map_action
assert_no_sorry LeanGeometry.nonempty_reflectionCoordinates
assert_no_sorry LeanGeometry.ReflectionCoordinates.powerMap
assert_no_sorry LeanGeometry.ReflectionCoordinates.continuous_powerMap
assert_no_sorry LeanGeometry.ReflectionCoordinates.isOpenMap_powerMap
assert_no_sorry LeanGeometry.ReflectionCoordinates.powerMap_subtype
assert_no_sorry LeanGeometry.ReflectionCoordinates.powerMap_eq_iff
assert_no_sorry LeanGeometry.ReflectionCoordinates.exists_quotient_homeomorph
