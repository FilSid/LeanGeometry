module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeWeight

/-! # A measurable extension of a maximal chart inverse -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology
local notation "V(" m ")" => (Fin m → ℂ)
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- Extend the inverse by a fixed point outside its target. -/
@[expose] noncomputable def maximalChartInverse (z : OpenPartialHomeomorph X V(n))
    (x₀ : X) (q : E(n)) : X := by
  classical
  exact if q ∈ (maximalEuclideanChart z).target then (maximalEuclideanChart z).symm q else x₀

/-- On the chart target, the extended inverse is the chart inverse. -/
theorem maximalChartInverse_apply (z : OpenPartialHomeomorph X V(n)) (x₀ : X)
    {q : E(n)} (hq : q ∈ (maximalEuclideanChart z).target) :
    maximalChartInverse z x₀ q = (maximalEuclideanChart z).symm q := by
  simp only [maximalChartInverse, ite_eq_left hq]

/-- The extension is Borel measurable. -/
theorem maximalChartInverse_measurable (z : OpenPartialHomeomorph X V(n)) (x₀ : X) :
    @Measurable E(n) X _ (borel X) (maximalChartInverse z x₀) := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let a := maximalEuclideanChart z
  have hm := a.symm.continuousOn.measurable_piecewise (g := fun _ ↦ x₀)
    continuousOn_const a.open_target.measurableSet
  change Measurable (maximalChartInverse z x₀)
  have he : a.target.piecewise a.symm (fun _ ↦ x₀) = maximalChartInverse z x₀ := by
    funext q
    by_cases hq : q ∈ a.target <;> simp [maximalChartInverse, Set.piecewise, hq, a]
  exact he ▸ hm

end LeanGeometry.Kahler
