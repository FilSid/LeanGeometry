module

import LeanGeometry.Ilmanen1995.FlatPlaneFlow
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenFlatPlaneFlow

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.StationaryPlane MeasureTheory Metric Set
open scoped ENNReal

assert_no_sorry StationaryPlane.injective
assert_no_sorry StationaryPlane.smooth
assert_no_sorry StationaryPlane.proper
assert_no_sorry StationaryPlane.immersion
assert_no_sorry StationaryPlane.stationary
assert_no_sorry StationaryPlane.area
assert_no_sorry StationaryPlane.density
assert_no_sorry StationaryPlane.ball_mass
assert_no_sorry StationaryPlane.initial_bound

-- In the native material measure the estimate is attained for every
-- permitted time, center on the plane, and positive radius.
example {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    smoothFlowArea flow smooth s
      ((fun x ↦ flow (s, x)) ⁻¹' ball (inclusion p) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [area hs]
  have h := ball_mass p hr
  rw [mass, Measure.map_apply inclusion.continuous.measurable measurableSet_ball] at h
  exact h

end LeanGeometryTests.IlmanenFlatPlaneFlow
