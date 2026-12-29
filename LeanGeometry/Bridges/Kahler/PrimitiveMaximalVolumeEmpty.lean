module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSliceWeight

/-! # Product-chart weights over missing fibers -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  {q : X → V(m)} {y : V(m)}
  {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  {z : OpenPartialHomeomorph X V(n)}

/-- If a fiber misses the adapted ambient chart, every product-chart weight
on that fiber is zero, without choosing a point of the fiber. -/
theorem maximalVolumeWeight_empty_fiber (Ω : PositiveVolume n X)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    (hempty : ∀ x, q x = y → x ∉ z.source)
    (cn : ℝ) (x₀ : X) (S : Set X) (ρ : X → ℝ≥0∞) (v : E(r)) :
    let a := maximalEuclideanChart z
    let t := (euclideanSplit P).symm (euclideanModelEquiv m y,v)
    a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
      (S.indicator ρ) (maximalChartInverse z x₀ t)) t = 0 := by
  let a := maximalEuclideanChart z
  let L := euclideanSplit P
  let t := L.symm (euclideanModelEquiv m y,v)
  change a.target.indicator _ t = 0
  have ht : t ∉ a.target := by
    intro ht
    have hp : a.symm t ∈ z.source := a.map_target ht
    have he := L.apply_symm_apply (euclideanModelEquiv m y,v)
    rw [euclideanSplit_apply] at he
    have hr : z (a.symm t) = (euclideanModelEquiv n).symm t := z.right_inv ht
    have hbase : euclideanModelEquiv m (q (a.symm t)) = euclideanModelEquiv m y := by
      exact (congrArg Prod.fst he).symm.trans (by rw [← hq _ hp, hr]) |>.symm
    exact hempty _ ((euclideanModelEquiv m).injective hbase) hp
  exact Set.indicator_of_notMem ht _

end LeanGeometry.Kahler
