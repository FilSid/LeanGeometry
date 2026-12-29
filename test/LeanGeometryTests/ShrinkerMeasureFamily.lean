module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureFamily
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

example [T2Space X]
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y)) (Ω : PositiveVolume n X)
    (z : X → OpenPartialHomeomorph X V(n))
    (hz : ∀ x, x ∈ (z x).source ∧ z x ∈ maximalAtlas I(n) ω X ∧
      ∀ p ∈ (z x).source, (P (z x p)).1 = q p)
    (B : Set E(d)) (hB : IsOpen B)
    (hproper : ∀ K : Set E(d), IsCompact K → K ⊆ B →
      IsCompact ((euclideanModelEquiv d ∘ q) ⁻¹' K))
    (m : X → ℝ) (hm : Continuous m) (hn : ∀ x, 0 ≤ m x) :
    let μ := fun y : E(d) ↦ (hb y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
    ContinuousOn (fun y ↦ ∫⁻ x, ENNReal.ofReal (m x.val) ∂μ y) B :=
  continuousOn_lintegral_inducedFiberVolume P q A hA b hb Ω z hz B hB hproper m hm hn

assert_no_sorry LeanGeometry.Kahler.continuousOn_lintegral_inducedFiberVolume
