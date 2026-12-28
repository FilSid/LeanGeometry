module

import LeanGeometry.Geometry.Kahler.FiberLogConcavity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

example (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    (ρ S R : ℝ → X → ℝ) (hρ : Continuous (Function.uncurry ρ))
    (hS : Continuous (Function.uncurry S)) (hR : Continuous (Function.uncurry R))
    (hp : ∀ t x, 0 < ρ t x)
    (hd : ∀ t x, HasDerivAt (fun s ↦ ρ s x) (-2 * S t x * ρ t x) t)
    (hs : ∀ t x, HasDerivAt (fun s ↦ S s x) (R t x) t)
    (hv : ∀ t > 0, let m := (∫ x, S t x * ρ t x ∂μ) / (∫ x, ρ t x ∂μ)
      2 * (∫ x, (S t x - m) ^ 2 * ρ t x ∂μ) ≤ ∫ x, R t x * ρ t x ∂μ) :
    ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (∫ x, ρ t x ∂μ)) := by
  exact concaveOn_log_fiber_mass μ ρ S R hρ hS hR hp hd hs hv

assert_no_sorry LeanGeometry.Kahler.concaveOn_log_fiber_mass
