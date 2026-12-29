module

import LeanGeometry.Topology.OrbitCoveringLift
import Mathlib.Util.AssertNoSorry

open LeanGeometry

example {G E X : Type*} [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace X]
    [Group G] [MulAction G X] [ContinuousSMul G X] [PathConnectedSpace G]
    [LocallyPathConnectedSpace G] [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) (y : E) (hfix : ∀ g : G, g • p y = p y) :
    ∃ _ : MulAction G E, ContinuousSMul G E ∧ ∀ (g : G) z, p (g • z) = g • p z :=
  exists_continuousSMul_lift_of_fixedPoint hp y hfix

assert_no_sorry LeanGeometry.exists_continuousSMul_lift_of_fixedPoint
