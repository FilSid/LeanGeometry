module

import LeanGeometry.Geometry.Kahler.GlobalVarianceContraction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Set Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [T2Space X]

example {A B : ℝ → X → ℂ}
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hd : ∀ t x, HasDerivAt (fun s ↦ A s x) (B t x) t)
    (ha : MemLp (A 0) 2 μ) (χ : ℕ → X → ℝ)
    (hc : ∀ j, Continuous (χ j)) (hk : ∀ j, HasCompactSupport (χ j))
    (hr : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1) (hl : ∀ x, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hb : ∀ j, ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ tsupport (χ j), ‖A t x‖ ≤ C)
    (hz : ∀ j s t, (∫ x, χ j x *
      (conj (B s x) * A t x - conj (A s x) * B t x).re ∂μ) = 0)
    {s : ℝ} (hs : s ≤ 0) :
    MemLp (A s) 2 μ ∧ (∫ x, ‖A s x‖ ^ 2 ∂μ) ≤ ∫ x, ‖A 0 x‖ ^ 2 ∂μ :=
  integral_sq_le_of_symmetric_derivative hA hB hd ha χ hc hk hr hl hb hz hs

assert_no_sorry LeanGeometry.Kahler.integral_sq_le_of_symmetric_derivative
