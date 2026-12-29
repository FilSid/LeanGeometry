module

import LeanGeometry.Topology.Paracompact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Util.AssertNoSorry

example (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X] : SigmaCompactSpace X :=
  LeanGeometry.sigmaCompactSpace_of_preconnected_paracompact X

example (X : Type*) [EMetricSpace X] [PreconnectedSpace X] [WeaklyLocallyCompactSpace X] :
    SigmaCompactSpace X :=
  LeanGeometry.sigmaCompactSpace_of_preconnected_paracompact X

assert_no_sorry LeanGeometry.sigmaCompactSpace_of_preconnected_paracompact
