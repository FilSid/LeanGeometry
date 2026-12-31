module

import LeanGeometry.Geometry.Complex.ReflectionInvariant
import Mathlib.Util.AssertNoSorry

open LeanGeometry Complex Set

variable {H E : Type*} [CommGroup H] [Finite H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

example (hD : D ∈ (σ).reflectingHyperplanes) (g : H) (z : E) :
    MapsTo (ρ g) D D ∧ ((B.e z).1 = 0 ↔ z ∈ D) ∧
    (B.e (ρ g z)).1 = (B.e (ρ g (B.e.symm (1, 0)))).1 * (B.e z).1 ∧
    normSq (B.e (ρ g z)).1 = normSq (B.e z).1 :=
  ⟨mapsTo_of_mem_reflectingHyperplanes hD g, B.fst_eq_zero_iff z, B.fst_action hD g z,
    B.normSq_fst_action hD g z⟩

assert_no_sorry LeanGeometry.mapsTo_of_mem_reflectingHyperplanes
assert_no_sorry LeanGeometry.ReflectionCoordinates.fst_eq_zero_iff
assert_no_sorry LeanGeometry.ReflectionCoordinates.fst_action
assert_no_sorry LeanGeometry.ReflectionCoordinates.normSq_fst_action
