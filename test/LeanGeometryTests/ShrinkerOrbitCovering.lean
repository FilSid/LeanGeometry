module

import LeanGeometry.Topology.OrbitCovering
import Mathlib.Util.AssertNoSorry

open LeanGeometry MulAction Set

variable {G E X : Type*} [Group G] [MulAction G E] [MulAction G X] {p : E →[G] X}

example : (∀ y, InjOn p (orbit G y)) ↔ (∀ (g : G) y, g • p y = p y → g • y = y) :=
  injOn_orbit_iff_stabilizer

assert_no_sorry LeanGeometry.injOn_orbit_iff_stabilizer

example (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) (x : X) :
    BijOn (Quotient.mk (orbitRel G E)) (p ⁻¹' {x})
      (p.orbitRelQuotientMap ⁻¹' {Quotient.mk (orbitRel G X) x}) :=
  bijOn_fiber_orbitQuotient hfix x

assert_no_sorry LeanGeometry.bijOn_fiber_orbitQuotient

variable [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace G] [CompactSpace G] [ContinuousInv G]
  [ContinuousSMul G E] [ContinuousConstSMul G X]

example (hp : IsLocalHomeomorph p) (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    IsLocalHomeomorph p.orbitRelQuotientMap :=
  isLocalHomeomorph_orbitRelQuotientMap hp hfix

assert_no_sorry LeanGeometry.isLocalHomeomorph_orbitRelQuotientMap

variable {D : Type*} [Group D] [MulAction D E]

example (hp : IsQuotientCoveringMap p D)
    (hcomm : ∀ (d : D) (g : G) (y : E), d • g • y = g • d • y)
    (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    IsCoveringMap p.orbitRelQuotientMap :=
  isCoveringMap_orbitRelQuotientMap hp hcomm hfix

assert_no_sorry LeanGeometry.isCoveringMap_orbitRelQuotientMap

example [PreconnectedSpace G] [PathConnectedSpace E] [SimplyConnectedSpace (orbitRel.Quotient G X)]
    (hp : IsQuotientCoveringMap p D) (hfix : ∀ (g : G) y, g • p y = p y → g • y = y) :
    Function.Injective p :=
  injective_of_simplyConnectedSpace_orbitQuotient hp hfix

assert_no_sorry LeanGeometry.injective_of_simplyConnectedSpace_orbitQuotient

section Connected

omit [T2Space X] [CompactSpace G] [ContinuousInv G] [ContinuousConstSMul G X]
variable [PreconnectedSpace G]

example (hp : IsQuotientCoveringMap p D) (d : D) (g : G) (y : E) :
    d • g • y = g • d • y :=
  smul_comm_of_quotientCoveringMap hp d g y

assert_no_sorry LeanGeometry.smul_comm_of_quotientCoveringMap

example (hp : IsQuotientCoveringMap p D) (g : G) (y : E)
    (h : ∃ x ∈ connectedComponentIn {z : X | g • z = z} (p y), ∀ a : G, a • x = x) :
    g • y = y :=
  smul_eq_self_of_connectedComponentIn_fixedPoints hp g y h

assert_no_sorry LeanGeometry.smul_eq_self_of_connectedComponentIn_fixedPoints

end Connected
