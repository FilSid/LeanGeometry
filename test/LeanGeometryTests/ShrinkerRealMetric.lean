module

import LeanGeometry.Geometry.Kahler.RealMetric
import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w) : (realMetricOfPositive w hw).inner = realMetricAt w :=
  realMetricOfPositive_inner w hw

example [CompactSpace X] [T2Space X] (hw : IsKahler w) :
    (realMetricOfPositive w hw).inner = (realMetric hw).inner := by
  refine (realMetricOfPositive_inner w hw).trans ?_
  funext x
  exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦
    (realMetricAt_apply w x u v).trans (realMetric_inner hw x u v).symm

assert_no_sorry KAWA.realMetricOfPositive
assert_no_sorry KAWA.realMetricOfPositive_inner
