import LeanGeometry.GMT.Density.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open LeanGeometry.GMT MeasureTheory Metric
open scoped ENNReal

example {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (μ : Measure E) (x : E)
    (r : ℝ) :
    massRatio 2 μ x r = μ (ball x r) / ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [massRatio, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.ofReal_mul Real.pi_pos.le]
