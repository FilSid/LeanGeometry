module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeInverse
import Mathlib.Util.AssertNoSorry

/-! # Measurable extension of a chart inverse -/

open KAWA LeanGeometry.Kahler Set MeasureTheory
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X]
  (z : OpenPartialHomeomorph X V(n)) (x₀ : X)

example (q : E(n)) : ∃ x : X, x = maximalChartInverse z x₀ q := ⟨_, rfl⟩
assert_no_sorry LeanGeometry.Kahler.maximalChartInverse

example {q : E(n)} (hq : q ∈ (maximalEuclideanChart z).target) :
    maximalChartInverse z x₀ q = (maximalEuclideanChart z).symm q :=
  maximalChartInverse_apply z x₀ hq
assert_no_sorry LeanGeometry.Kahler.maximalChartInverse_apply

example : @Measurable E(n) X _ (borel X) (maximalChartInverse z x₀) :=
  maximalChartInverse_measurable z x₀
assert_no_sorry LeanGeometry.Kahler.maximalChartInverse_measurable
