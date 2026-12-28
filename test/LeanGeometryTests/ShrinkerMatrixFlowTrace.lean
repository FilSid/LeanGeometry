module

import LeanGeometry.Geometry.Kahler.MatrixFlowTrace
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

example (w b : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ)
    (hi : IsUnit (rescaledMetricMatrix w Φ a e z t).det) :
    ((rescaledMetricMatrix w Φ a e z t)⁻¹ * rescaledMetricMatrix b Φ a e z t).trace.re =
      preferredTrace w b.val (Φ t (e.val.symm z)) := by
  exact trace_rescaledMetricMatrix w b Φ a e z t hi

assert_no_sorry LeanGeometry.Kahler.trace_rescaledMetricMatrix
