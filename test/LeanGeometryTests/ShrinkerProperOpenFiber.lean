module

import LeanGeometry.Topology.ProperOpenFiber
import Mathlib.Util.AssertNoSorry

open Function LeanGeometry Set

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example [Nonempty X] [PreconnectedSpace Y] {f : X → Y}
    (hc : IsClosedMap f) (ho : IsOpenMap f) : Surjective f :=
  surjective_of_isClosedMap_isOpenMap hc ho

example [T2Space X] [PreconnectedSpace X]
    {f : X → E} (hf : IsProperMap f) (ho : IsOpenMap f)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ IsOpen U ∧ ∀ y, IsPreconnected (U ∩ f ⁻¹' {y}))
    {S : Set E} (hS : IsPreconnected S) : IsPreconnected (f ⁻¹' S) :=
  isPreconnected_preimage_of_proper_open hf ho hloc hS

assert_no_sorry LeanGeometry.surjective_of_isClosedMap_isOpenMap
assert_no_sorry LeanGeometry.isPreconnected_preimage_of_proper_open
