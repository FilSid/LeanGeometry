module

public import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeFiberIntegral

/-! # Matching product-coordinate integrals to fiber masses -/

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

/-- On a fiber meeting the chart, its mass and the product-coordinate
integral differ by the ratio of the dimensional volume constants. -/
theorem fiber_mass_eq_product_integral (Ω : PositiveVolume n X)
    (h : IsFiberSlice q y P z u) (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    {cn cr : ℝ} (hcn : 0 < cn) (hcr : 0 < cr) (x₀ : X)
    (S : Set X) (hSz : S ⊆ z.source) (ρ : X → ℝ≥0∞)
    (hS : @MeasurableSet X (borel X) S) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ)
    (μ : @Measure {x // q x = y} (borel {x // q x = y}))
    (hμ : letI : MeasurableSpace {x // q x = y} := borel _
      μ.restrict u.source = maximalChartVolume (inducedFiberVolume Ω A hA) u cr) :
    letI : MeasurableSpace {x // q x = y} := borel _
    let a := maximalEuclideanChart z
    let L := euclideanSplit P
    let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
      (S.indicator ρ) (maximalChartInverse z x₀ t))
    (∫⁻ v, W (L.symm (euclideanModelEquiv m y,v)) ∂volume) =
      ENNReal.ofReal (cn / cr) * ∫⁻ x, (S.indicator ρ) x.val ∂μ := by
  let : MeasurableSpace X := borel X
  let : MeasurableSpace {x // q x = y} := borel _
  let a := maximalEuclideanChart z
  let b := maximalEuclideanChart u
  let L := euclideanSplit P
  let W := a.target.indicator (fun t ↦ maximalVolumeWeight Ω z cn t *
    (S.indicator ρ) (maximalChartInverse z x₀ t))
  let D := b.target.indicator (fun v ↦ maximalVolumeWeight (inducedFiberVolume Ω A hA) u cr v *
    (S.indicator ρ) (b.symm v).val)
  have he : ∀ v, W (L.symm (euclideanModelEquiv m y,v)) = ENNReal.ofReal (cn / cr) * D v :=
    fun v ↦ maximalVolumeWeight_fiber_slice A hA Ω h hq hcn hcr x₀ S ρ v
  rw [fiber_mass_chart_integral A hA Ω h cr S hSz ρ hS hρ μ hμ]
  calc
    (∫⁻ v, W (L.symm (euclideanModelEquiv m y,v)) ∂volume) =
        ∫⁻ v, ENNReal.ofReal (cn / cr) * D v ∂volume := lintegral_congr he
    _ = ENNReal.ofReal (cn / cr) * ∫⁻ v, D v ∂volume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end LeanGeometry.Kahler
