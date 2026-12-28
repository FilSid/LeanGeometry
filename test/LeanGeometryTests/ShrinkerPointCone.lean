module

import LeanGeometry.Bridges.Kahler.PointCone
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Topology MeasureTheory
open scoped Manifold ContDiff

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin 0 → ℂ) X]

example [PreconnectedSpace X] : Subsingleton X := by
  exact subsingleton_of_chart_zero

assert_no_sorry LeanGeometry.Kahler.subsingleton_of_chart_zero

example [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y]
    {j : X → Y} (hd : DenseRange j) (F : Y → ℝ) (o : Y) :
    Function.Surjective j ∧ Subsingleton Y ∧ ∀ y, F y - F o = 0 := by
  exact dense_range_chart_zero hd F o

assert_no_sorry LeanGeometry.Kahler.dense_range_chart_zero

example (w : ↥(closedForms 0 X)) :
    w = 0 ∧ IsWeakPotential w ⊤ 0 := by
  exact weakPotential_chart_zero w

assert_no_sorry LeanGeometry.Kahler.weakPotential_chart_zero
