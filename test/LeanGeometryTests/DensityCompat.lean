module

import LeanGeometry.Bridges.Varifold.Stationary
import LeanGeometry.GMT.Varifold.Stationary
import Mathlib.Util.AssertNoSorry

/-! # Normalization and stationary density tests -/

assert_not_imported PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow

open LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold MeasureTheory Metric Set

variable {m : ℕ}

example (x : EuclideanSpace ℝ (Fin m)) :
    lowerDensity m volume x = 1 ∧ upperDensity m volume x = 1 :=
  ⟨(hasDensityAt_volume x).lowerDensity_eq, (hasDensityAt_volume x).upperDensity_eq⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}
  {x : E} {R : ℝ}

example : IsStationaryVarifoldOn m U (toPaperLib V) ↔ IsStationaryOn U V :=
  toPaperLib_stationary_iff

example (h : IsStationaryOn U V) (hU : closedBall x R ⊆ U) :
    MonotoneOn (massRatio m (weight V) x) (Ioo 0 R) :=
  monotoneOn_massRatio_of_stationary h hU

example (h : IsStationaryOn U V) (hx : x ∈ U) :
    upperDensity m (weight V) x = lowerDensity m (weight V) x ∧
      lowerDensity m (weight V) x < ⊤ :=
  ⟨(hasDensityAt_of_stationary h hx).upperDensity_eq, lowerDensity_lt_top_of_stationary h hx⟩

assert_no_sorry LeanGeometry.GMT.lowerDensity_le_upperDensity
assert_no_sorry LeanGeometry.GMT.HasDensityAt.lowerDensity_eq
assert_no_sorry LeanGeometry.GMT.HasDensityAt.upperDensity_eq
assert_no_sorry LeanGeometry.GMT.massRatio_zero
assert_no_sorry LeanGeometry.GMT.massRatio_volume
assert_no_sorry LeanGeometry.Compat.toPaperLib_volumeRatio
assert_no_sorry LeanGeometry.Compat.toPaperLib_lowerDensity
assert_no_sorry LeanGeometry.Compat.toPaperLib_stationary
assert_no_sorry LeanGeometry.GMT.hasDensityAt_volume
assert_no_sorry LeanGeometry.GMT.hasDensityAt_zero
assert_no_sorry LeanGeometry.Compat.toPaperLib_stationary_iff
assert_no_sorry LeanGeometry.Compat.monotoneOn_massRatio_of_stationary
assert_no_sorry LeanGeometry.Compat.hasDensityAt_of_stationary
assert_no_sorry LeanGeometry.Compat.lowerDensity_lt_top_of_stationary

assert_no_sorry LeanGeometry.GMT.massRatio
assert_no_sorry LeanGeometry.GMT.lowerDensity
assert_no_sorry LeanGeometry.GMT.upperDensity
assert_no_sorry LeanGeometry.GMT.Varifold.IsStationaryOn
