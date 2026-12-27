module

public import LeanGeometry.GMT.Density.Basic
public import LeanGeometry.GMT.Varifold.FirstVariation
import LeanGeometry.Bridges.Varifold.Stationary
import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity

/-! # Mass ratios and density for stationary varifolds

Transfer monotonicity in the interior using the common open-ball normalization.
The argument requires neither integrality nor a prescribed value on the boundary.
-/

namespace LeanGeometry.Compat

open MeasureTheory Metric Set GMT GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ}

variable {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}

variable [BorelSpace E] {x : E} {R : ℝ}

/-- Stationarity gives monotonicity inside the domain without integrality assumptions. -/
public theorem monotoneOn_massRatio_of_stationary
    (h : IsStationaryOn U V) (hU : closedBall x R ⊆ U) :
    MonotoneOn (massRatio m (weight V) x) (Ioo 0 R) := by
  rw [← toPaperLib_volumeRatio]
  exact (toPaperLib_stationary h).monotoneOn_varifoldVolumeRatio hU

/-- At every interior point the lower density is the actual density. -/
public theorem hasDensityAt_of_stationary
    (h : IsStationaryOn U V) (hx : x ∈ U) :
    HasDensityAt m (weight V) x (lowerDensity m (weight V) x) := by
  rw [HasDensityAt, ← toPaperLib_volumeRatio, ← toPaperLib_lowerDensity]
  exact (toPaperLib_stationary h).tendsto_varifoldVolumeRatio hx

public theorem lowerDensity_lt_top_of_stationary
    (h : IsStationaryOn U V) (hx : x ∈ U) :
    lowerDensity m (weight V) x < ⊤ := by
  rw [← toPaperLib_lowerDensity]
  exact (toPaperLib_stationary h).varifoldLowerDensity_lt_top hx

end LeanGeometry.Compat
