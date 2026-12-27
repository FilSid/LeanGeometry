module

public import LeanGeometry.Bridges.Varifold.FirstVariation.Basic
public import LeanGeometry.GMT.Density.Basic

/-! # Mass ratios and densities under the projection representation

Both models use open balls with the same Euclidean normalization.
The projection map preserves and reflects stationarity.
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

end LeanGeometry.Compat
