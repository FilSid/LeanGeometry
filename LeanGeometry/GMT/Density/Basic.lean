module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Normalized densities of measures

We use the open balls and Euclidean normalization of GMT-stack, *Measure theory*.
The mass ratio takes values in `ℝ≥0∞` so that infinite mass and infinite density
remain meaningful. All density limits use positive radii.
-/

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Topology
open scoped ENNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The mass in an open ball divided by the volume of a Euclidean
`m`-ball of the same positive radius. -/
@[expose] public noncomputable def massRatio (m : ℕ) (μ : Measure E) (x : E) (r : ℝ) : ℝ≥0∞ :=
  μ (ball x r) /
    (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * ENNReal.ofReal (r ^ m))

/-- Lower `m`-dimensional density. -/
@[expose] public noncomputable def lowerDensity (m : ℕ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  liminf (massRatio m μ x) (𝓝[>] 0)

/-- Upper `m`-dimensional density. -/
@[expose] public noncomputable def upperDensity (m : ℕ) (μ : Measure E) (x : E) : ℝ≥0∞ :=
  limsup (massRatio m μ x) (𝓝[>] 0)

/-- The normalized mass ratios converge to `d` as the radius decreases to zero. -/
@[expose] public def HasDensityAt (m : ℕ) (μ : Measure E) (x : E) (d : ℝ≥0∞) : Prop :=
  Tendsto (massRatio m μ x) (𝓝[>] 0) (𝓝 d)

public theorem lowerDensity_le_upperDensity (m : ℕ) (μ : Measure E) (x : E) :
    lowerDensity m μ x ≤ upperDensity m μ x :=
  liminf_le_limsup

variable {m : ℕ} {μ : Measure E} {x : E} {d : ℝ≥0∞}

public theorem HasDensityAt.lowerDensity_eq (h : HasDensityAt m μ x d) :
    lowerDensity m μ x = d :=
  Tendsto.liminf_eq h

public theorem HasDensityAt.upperDensity_eq (h : HasDensityAt m μ x d) :
    upperDensity m μ x = d :=
  Tendsto.limsup_eq h

@[simp] public theorem massRatio_zero (m : ℕ) (x : E) (r : ℝ) :
    massRatio m 0 x r = 0 := by
  simp [massRatio]

public theorem hasDensityAt_zero (m : ℕ) (x : E) : HasDensityAt m 0 x 0 :=
  tendsto_const_nhds.congr fun r ↦ (massRatio_zero m x r).symm

/-- The normalizing factor is the volume of the open ball at any center. -/
public theorem massRatio_volume (x : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    massRatio m volume x r = 1 := by
  have hvol := Measure.addHaar_ball_of_pos volume x hr
  rw [finrank_euclideanSpace_fin, mul_comm] at hvol
  rw [massRatio, ← hvol]
  exact ENNReal.div_self (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-- Euclidean volume has density one everywhere, including in dimension zero. -/
public theorem hasDensityAt_volume (x : EuclideanSpace ℝ (Fin m)) :
    HasDensityAt m volume x 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (massRatio_volume x hr).symm

end LeanGeometry.GMT
