module

import LeanGeometry.Geometry.Kahler.FiberVariation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]


example (μ : Measure X) [IsFiniteMeasure μ]
    (ρ S R : ℝ → X → ℝ) (hρ : Continuous (Function.uncurry ρ))
    (hS : Continuous (Function.uncurry S)) (hR : Continuous (Function.uncurry R))
    (hd : ∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * S t x * ρ t x) t)
    (hs : ∀ t x, HasDerivAt (fun s ↦ S s x) (R t x) t) (t m : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, ρ s x ∂μ) (-2 * ∫ x, S t x * ρ t x ∂μ) t ∧
    HasDerivAt (fun s ↦ ∫ x, (S s x - m) * ρ s x ∂μ)
      ((∫ x, R t x * ρ t x ∂μ) - 2 * (∫ x, (S t x - m) ^ 2 * ρ t x ∂μ) -
        2 * m * ∫ x, (S t x - m) * ρ t x ∂μ) t := by
  exact hasDerivAt_fiber_moments μ ρ S R hρ hS hR hd hs t m

assert_no_sorry LeanGeometry.Kahler.hasDerivAt_fiber_moments
