module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureDisintegration
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function MeasureTheory IsManifold Matrix
open scoped Manifold ContDiff Topology ENNReal ComplexOrder
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T2Space X] [SigmaCompactSpace X] [Nonempty X]
  {w : ↥(closedForms n X)}

example
    (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r)
    (T : Finset (Fin n)) (hT : T.card = d)
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    (hq : ∀ (g : Chart n X) z, z ∈ g.val.target → ContDiffAt ℂ ω (q ∘ g.val.symm) z)
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y))
    (hpull : ∀ y (e : Chart r {x // q x = (euclideanModelEquiv d).symm y}) (g : Chart n X) v,
      v ∈ e.val.target → (e.val.symm v).val ∈ g.val.source →
      ∀ u t, (b y).val e v ![u,t] =
        w.val g (g.val (e.val.symm v).val)
          ![fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v u,
            fderiv ℂ (fun z ↦ g.val (e.val.symm z).val) v t])
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (ρ : X → ℝ≥0∞) (hρ : @Measurable X ℝ≥0∞ (borel X) _ ρ) :
    letI : MeasurableSpace X := borel X
    let Q := ∑ i, ddC n X (smoothProjectionSq q hq i)
    let M := (hw.measureOfVolume hw.volume).withDensity
      (fun x ↦ ENNReal.ofReal (horizontalMixedDensity w Q w T x))
    let D := fun y : E(d) ↦ ENNReal.ofReal ((2 : ℝ) ^ d) *
      ∫⁻ x, ρ x.val ∂(hb y).measureOfVolume (hb y).volume
    AEMeasurable D (MeasureTheory.volume : Measure E(d)) ∧
      (M.withDensity ρ).map (fun x ↦ euclideanModelEquiv d (q x)) =
        (MeasureTheory.volume : Measure E(d)).withDensity D :=
  hw.map_horizontalMixedDensity_eq_fiber_integral σ T hT P q hq A hA b hb hpull z hz ρ hρ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.map_horizontalMixedDensity_eq_fiber_integral
