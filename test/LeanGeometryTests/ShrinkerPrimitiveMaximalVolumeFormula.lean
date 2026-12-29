module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFormula
import Mathlib.Util.AssertNoSorry

/-! # Common-constant positive volume measure in maximal charts -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))

example (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
      [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
      (z : OpenPartialHomeomorph X V(n)) (_hz : z ∈ maximalAtlas I(n) ω X),
      letI : MeasurableSpace X := borel X
      (hw.measureOfVolume Ω).restrict z.source = maximalChartVolume Ω z c :=
  exists_measureOfVolume_maximalChart n
assert_no_sorry LeanGeometry.Kahler.exists_measureOfVolume_maximalChart

example (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
      [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X]
      {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
      (z : OpenPartialHomeomorph X V(n)) (_hz : z ∈ maximalAtlas I(n) ω X),
      letI : MeasurableSpace X := borel X
      let a := maximalEuclideanChart z
      (hw.measureOfVolume Ω).restrict z.source =
        ((volume.restrict a.target).withDensity (fun q ↦ ENNReal.ofReal
          (c * Ω.atlasDensity z (a.symm q)))).map a.symm :=
  exists_measureOfVolume_maximalChart_density n
assert_no_sorry LeanGeometry.Kahler.exists_measureOfVolume_maximalChart_density
