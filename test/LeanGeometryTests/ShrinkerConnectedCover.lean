module

import LeanGeometry.Topology.ConnectedCover
import Mathlib.Util.AssertNoSorry

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

example [ConnectedSpace Y] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) : IsHomeomorph p :=
  hp.isHomeomorph_of_simplyConnectedSpace

assert_no_sorry IsCoveringMap.isHomeomorph_of_simplyConnectedSpace

variable {G : Type*} [Group G] [MulAction G Y]

example [ConnectedSpace Y] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) : Subsingleton G :=
  hp.subsingleton_of_simplyConnectedSpace

assert_no_sorry IsQuotientCoveringMap.subsingleton_of_simplyConnectedSpace

example [TopologicalSpace G] [DiscreteTopology G] [ProperSMul G Y] [IsCancelSMul G Y]
    (hp : IsQuotientMap p) (horbit : ∀ {y z}, p y = p z ↔ y ∈ MulAction.orbit G z) :
    IsQuotientCoveringMap p G :=
  hp.isQuotientCoveringMap_of_properSMul horbit

assert_no_sorry Topology.IsQuotientMap.isQuotientCoveringMap_of_properSMul

variable [Finite G] [T2Space Y] [ContinuousConstSMul G Y] [IsCancelSMul G Y]

example (hp : IsQuotientMap p) (horbit : ∀ {y z}, p y = p z ↔ y ∈ MulAction.orbit G z) :
    IsQuotientCoveringMap p G :=
  hp.isQuotientCoveringMap_of_finite horbit

assert_no_sorry Topology.IsQuotientMap.isQuotientCoveringMap_of_finite

example [ConnectedSpace Y] [SimplyConnectedSpace (Quotient (MulAction.orbitRel G Y))]
    [LocallyPathConnectedSpace (Quotient (MulAction.orbitRel G Y))] : Subsingleton G :=
  MulAction.subsingleton_of_simplyConnectedSpace_quotient G Y

assert_no_sorry MulAction.subsingleton_of_simplyConnectedSpace_quotient

-- The base may be a given space with an orbit projection, without changing its type.
example [ConnectedSpace Y] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsQuotientMap p) (horbit : ∀ {y z}, p y = p z ↔ y ∈ MulAction.orbit G z) :
    IsHomeomorph p ∧ Subsingleton G := by
  have h := hp.isQuotientCoveringMap_of_finite horbit
  exact ⟨h.isCoveringMap.isHomeomorph_of_simplyConnectedSpace,
    h.subsingleton_of_simplyConnectedSpace⟩
