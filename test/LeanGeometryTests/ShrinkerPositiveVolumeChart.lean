module

import LeanGeometry.Bridges.Kahler.PositiveVolumeChart
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory
open scoped ContDiff Manifold

example (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
      [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (p : X),
      letI : MeasurableSpace X := borel X
      let a := euclideanChart (achart (Fin n → ℂ) p)
      (hw.measureOfVolume Ω).restrict a.source =
        ((MeasureTheory.volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal
          (c * Ω.density (achart (Fin n → ℂ) p) ((euclideanModelEquiv n).symm y)))).map a.symm :=
  exists_measureOfVolume_chart n

example {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (p : X) :
    letI : MeasurableSpace X := borel X
    let a := euclideanChart (achart (Fin n → ℂ) p)
    ∃ d : EuclideanSpace ℂ (Fin n) → ℝ, (∀ y ∈ a.target, 0 < d y) ∧ ContDiffOn ℝ ∞ d a.target ∧
      (hw.measureOfVolume Ω).restrict a.source =
        ((MeasureTheory.volume.restrict a.target).withDensity
          (fun y ↦ ENNReal.ofReal (d y))).map a.symm :=
  hw.exists_smooth_measure_density Ω p

assert_no_sorry LeanGeometry.Kahler.exists_measureOfVolume_chart
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_smooth_measure_density
