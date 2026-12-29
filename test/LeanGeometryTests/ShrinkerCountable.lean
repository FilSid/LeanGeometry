module

import LeanGeometry.Bridges.Kahler.ShrinkerCountable
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped ContDiff Manifold

example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} (h : IsCompleteMetric w) : SigmaCompactSpace X :=
  h.sigmaCompactSpace

assert_no_sorry LeanGeometry.Kahler.IsCompleteMetric.sigmaCompactSpace
