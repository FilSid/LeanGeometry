module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeSlice
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFiber
public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeLocal

/-! # Matching ambient and fiber weights in product coordinates -/

public section
namespace LeanGeometry.Kahler

open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n m r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] {q : X → V(m)} {y : V(m)}
  {P : V(n) ≃L[ℂ] (V(m) × V(r))}
  [ChartedSpace V(r) {x // q x = y}] [IsManifold I(r) ω {x // q x = y}]
  (A : Chart r {x // q x = y} → OpenPartialHomeomorph X V(n))
  (hA : ∀ e, IsFiberSlice q y P (A e) e.val)
  {z : OpenPartialHomeomorph X V(n)} {u : OpenPartialHomeomorph {x // q x = y} V(r)}

/-- At every vertical coordinate, the ambient product weight equals the
fiber chart weight with the ratio of the dimensional constants. -/
theorem maximalVolumeWeight_fiber_slice (Ω : PositiveVolume n X)
    (h : IsFiberSlice q y P z u) (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    {cn cr : ℝ} (hcn : 0 < cn) (hcr : 0 < cr) (x₀ : X)
    (S : Set X) (ρ : X → ℝ≥0∞) (v : E(r)) :
    let a := maximalEuclideanChart z
    let b := maximalEuclideanChart u
    let t := (euclideanSplit P).symm (euclideanModelEquiv m y,v)
    let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
      (S.indicator ρ) (maximalChartInverse z x₀ t))
    W t = ENNReal.ofReal (cn / cr) *
      b.target.indicator (fun v ↦ maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr v *
        (S.indicator ρ) (b.symm v).val) v := by
  classical
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let t := (euclideanSplit P).symm (euclideanModelEquiv m y,v)
  change a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
    (S.indicator ρ) (maximalChartInverse z x₀ t)) t = ENNReal.ofReal (cn / cr) *
    b.target.indicator (fun v ↦ maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr v *
      (S.indicator ρ) (b.symm v).val) v
  have htiff : t ∈ a.target ↔ v ∈ b.target := euclideanSplit_fiber_target h hq v
  by_cases hv : v ∈ b.target
  · have ht : t ∈ a.target := htiff.mpr hv
    have hinv := euclideanSplit_fiber_inverse h hv
    have hu : b.symm v ∈ u.source := b.map_target hv
    have hd := inducedFiberVolume_atlasDensity A Ω hA h hu
    simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hv,
      maximalChartInverse_apply z x₀ ht, maximalVolumeWeight_apply Ω z cn ht,
      maximalVolumeWeight_apply (inducedFiberVolume Ω A hA) u cr hv]
    have hinv' : a.symm t = (b.symm v).val := hinv
    change ENNReal.ofReal (cn * Ω.atlasDensity z (a.symm t)) * (S.indicator ρ) (a.symm t) =
      ENNReal.ofReal (cn / cr) * (ENNReal.ofReal
        (cr * (inducedFiberVolume Ω A hA).atlasDensity u (b.symm v)) *
        (S.indicator ρ) (b.symm v).val)
    rw [hinv', hd, ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hcn.le hcr.le)]
    have hc : cn / cr * (cr * Ω.atlasDensity z (b.symm v).val) =
        cn * Ω.atlasDensity z (b.symm v).val := by
      rw [← mul_assoc, div_mul_cancel₀ _ hcr.ne']
    rw [hc]
  · have ht : t ∉ a.target := fun ht ↦ hv (htiff.mp ht)
    simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem hv, mul_zero]

end LeanGeometry.Kahler
