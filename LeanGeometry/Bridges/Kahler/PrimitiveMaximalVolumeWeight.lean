module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeTransition
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSmooth

/-! # Measurable weights in maximal charts -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

/-- The coordinate density, extended by zero outside the chart target. -/
@[expose] noncomputable def maximalVolumeWeight (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (c : ℝ) (q : E(n)) : ℝ≥0∞ := by
  classical
  exact if q ∈ (maximalEuclideanChart z).target then
    ENNReal.ofReal (c * Ω.atlasDensity z ((maximalEuclideanChart z).symm q)) else 0

/-- The extended coordinate density is measurable. -/
theorem maximalVolumeWeight_measurable (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X) (c : ℝ) :
    Measurable (maximalVolumeWeight Ω z c) := by
  classical
  let a := maximalEuclideanChart z
  have hc : ContinuousOn (fun q : E(n) ↦ c * Ω.atlasDensity z (a.symm q)) a.target := by
    intro q hq
    have hq' : (euclideanModelEquiv n).symm q ∈ z.target := hq
    have h := (Ω.atlasDensity_maximal_smooth hz hq').comp q
      (euclideanModelEquiv n).symm.contDiff.contDiffAt
    exact (contDiffAt_const.mul h).continuousAt.continuousWithinAt
  have hm := hc.measurable_piecewise (g := fun _ ↦ (0 : ℝ)) continuousOn_const a.open_target.measurableSet
  have hme := ENNReal.measurable_ofReal.comp hm
  have he : ENNReal.ofReal ∘ a.target.piecewise
      (fun q ↦ c * Ω.atlasDensity z (a.symm q)) (fun _ ↦ 0) = maximalVolumeWeight Ω z c := by
    funext q
    by_cases hq : q ∈ a.target <;> simp [maximalVolumeWeight, Set.piecewise, hq, a]
  exact he ▸ hme

omit [IsManifold I(n) ω X] in
/-- On the chart target, the extended weight is the volume coefficient. -/
theorem maximalVolumeWeight_apply (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (c : ℝ) {q : E(n)}
    (hq : q ∈ (maximalEuclideanChart z).target) :
    maximalVolumeWeight Ω z c q = ENNReal.ofReal (c * Ω.atlasDensity z ((maximalEuclideanChart z).symm q)) := by
  simp only [maximalVolumeWeight, ite_eq_left hq]

end LeanGeometry.Kahler
