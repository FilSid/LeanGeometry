module

public import LeanGeometry.Compat.Varifold.FirstVariation.Basic
public import LeanGeometry.GMT.Density.Basic
import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity

/-! # Mass ratios and densities under the projection representation

Both models use open balls with the same Euclidean normalization. PaperLib's
stationary monotonicity theorem therefore applies to the spatial weight directly.
-/

namespace LeanGeometry.Compat

open MeasureTheory Metric Set GMT GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {m : ℕ}

/-- The two mass ratios agree as functions of radius. -/
public theorem toPaperLib_volumeRatio (V : Measure (E × OpenGA.Grassmannian E m)) (x : E) :
    varifoldVolumeRatio m (toPaperLib V) x = massRatio m (weight V) x := by
  funext r
  rw [varifoldVolumeRatio_def, toPaperLib_weight]
  rfl

public theorem toPaperLib_lowerDensity (V : Measure (E × OpenGA.Grassmannian E m)) (x : E) :
    varifoldLowerDensity m (toPaperLib V) x = lowerDensity m (weight V) x := by
  rw [varifoldLowerDensity_def, toPaperLib_volumeRatio]
  rfl

variable {U : Set E} {V : Measure (E × OpenGA.Grassmannian E m)}

/-- An interior test field has the same first variation in both models. -/
public theorem toPaperLib_stationary [OpensMeasurableSpace E] (h : IsStationaryOn U V) :
    IsStationaryVarifoldOn m U (toPaperLib V) := by
  refine ⟨toPaperLib_varifold h.1, ?_⟩
  intro X hX
  rw [toPaperLib_firstVariation]
  exact h.2 hX

/-- Passing to orthogonal projection operators preserves and reflects stationarity. -/
public theorem toPaperLib_stationary_iff [OpensMeasurableSpace E] :
    IsStationaryVarifoldOn m U (toPaperLib V) ↔ IsStationaryOn U V := by
  refine ⟨?_, toPaperLib_stationary⟩
  intro h
  refine ⟨⟨h.1.1, ?_, ?_⟩, ?_⟩
  · rw [← toPaperLib_apply V h.1.1.measurableSet.compl]
    apply measure_mono_null _ h.1.2.1
    intro p hp hU
    exact hp.1 hU.1
  · intro K hK hKU
    rw [← toPaperLib_apply V hK.measurableSet]
    exact h.1.2.2 K hK hKU
  · intro X hX
    rw [← toPaperLib_firstVariation]
    exact h.2 hX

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
