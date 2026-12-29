module

import LeanGeometry.Bridges.Kahler.ProjectionDensityChart
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory Set
open scoped Manifold ContDiff ENNReal
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [T2Space X] [SigmaCompactSpace X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w)
    {π : X → V(d)} (hπ : Continuous π) (ρ : ℝ → X → ℝ) (hρ : ∀ t, Continuous (ρ t))
    (M : ℝ → V(d) → ℝ) (hM : ∀ t, Continuous (M t)) (hp : ∀ t y, 0 < M t y)
    (hc : ∀ y, ConcaveOn ℝ (Ici 0) (fun t ↦ Real.log (M t y)))
    (hmap :
      letI : MeasurableSpace X := borel X
      ∀ t, ((hw.measureOfVolume hw.volume).withDensity (fun x ↦ ENNReal.ofReal (ρ t x))).map
        (euclideanModelEquiv d ∘ π) =
          (MeasureTheory.volume : Measure E(d)).withDensity
            (fun y ↦ ENNReal.ofReal (M t ((euclideanModelEquiv d).symm y)))) :
    HasConcaveProjectionDensities hw ρ π id d :=
  hw.hasConcaveProjectionDensities_of_global hπ ρ hρ M hM hp hc hmap

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasConcaveProjectionDensities_of_global
