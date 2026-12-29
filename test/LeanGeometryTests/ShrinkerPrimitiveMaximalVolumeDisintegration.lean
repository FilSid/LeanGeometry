module

import LeanGeometry.Bridges.Kahler.PrimitiveMaximalVolumeDisintegration
import Mathlib.Util.AssertNoSorry

/-! # Local disintegration with actual induced fiber measures -/

open KAWA LeanGeometry.Kahler Set MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)

example {n m r : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    [T2Space X] [SigmaCompactSpace X]
    (P : V(n) ≃L[ℂ] (V(m) × V(r))) (q : X → V(m))
    (hqmeas : @Measurable X V(m) (borel X) _ q)
    [∀ y : E(m), ChartedSpace V(r) {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), IsManifold I(r) ω {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), T2Space {x // q x = (euclideanModelEquiv m).symm y}]
    [∀ y : E(m), SigmaCompactSpace {x // q x = (euclideanModelEquiv m).symm y}]
    (A : ∀ y : E(m), Chart r {x // q x = (euclideanModelEquiv m).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv m).symm y) P (A y e) e.val)
    (w : ↥(closedForms n X)) (hw : IsPositiveForm w)
    (wf : ∀ y : E(m), ↥(closedForms r {x // q x = (euclideanModelEquiv m).symm y}))
    (hwf : ∀ y, IsPositiveForm (wf y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : OpenPartialHomeomorph X V(n)),
      z ∈ maximalAtlas I(n) ω X → (∀ x ∈ z.source, (P (z x)).1 = q x) →
      ∀ (_x₀ : X) (Ω : PositiveVolume n X) (S : Set X) (ρ : X → ℝ≥0∞),
      @MeasurableSet X (borel X) S → S ⊆ z.source → @Measurable X ℝ≥0∞ (borel X) _ ρ →
      letI : MeasurableSpace X := borel X
      let μf := fun y : E(m) ↦ (hwf y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
      let D := fun y : E(m) ↦ ENNReal.ofReal C *
        ∫⁻ x, (S.indicator ρ) x.val ∂μf y
      AEMeasurable D (volume : Measure E(m)) ∧
        (((hw.measureOfVolume Ω).withDensity ρ).restrict S).map
          (fun x ↦ euclideanModelEquiv m (q x)) = (volume : Measure E(m)).withDensity D :=
  exists_local_fiber_disintegration P q hqmeas A hA w hw wf hwf
assert_no_sorry LeanGeometry.Kahler.exists_local_fiber_disintegration
