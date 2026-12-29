module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureSlice
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter Function MeasureTheory IsManifold
open scoped Manifold ContDiff Topology ENNReal
local notation "V(" m ")" => (Fin m → ℂ)
local notation "I(" m ")" => 𝓘(ℂ, V(m))
local notation "E(" m ")" => EuclideanSpace ℂ (Fin m)
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X]

example
    (P : V(n) ≃L[ℂ] (V(d) × V(r))) (q : X → V(d))
    [∀ y : E(d), ChartedSpace V(r) {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), IsManifold I(r) ω {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), T2Space {x // q x = (euclideanModelEquiv d).symm y}]
    [∀ y : E(d), SigmaCompactSpace {x // q x = (euclideanModelEquiv d).symm y}]
    (A : ∀ y : E(d), Chart r {x // q x = (euclideanModelEquiv d).symm y} →
      OpenPartialHomeomorph X V(n))
    (hA : ∀ y e, IsFiberSlice q ((euclideanModelEquiv d).symm y) P (A y e) e.val)
    (b : ∀ y : E(d), ↥(closedForms r {x // q x = (euclideanModelEquiv d).symm y}))
    (hb : ∀ y, IsPositiveForm (b y)) (Ω : PositiveVolume n X)
    (z : OpenPartialHomeomorph X V(n)) (hz : z ∈ maximalAtlas I(n) ω X)
    (hq : ∀ x ∈ z.source, (P (z x)).1 = q x)
    (ρ : X → ℝ) (hρ : Continuous ρ) (hK : HasCompactSupport ρ) (hS : tsupport ρ ⊆ z.source) :
    let μ := fun y : E(d) ↦ (hb y).measureOfVolume (inducedFiberVolume Ω (A y) (hA y))
    Continuous (fun y ↦ ∫⁻ x, ENNReal.ofReal (ρ x.val) ∂μ y) :=
  continuous_lintegral_inducedFiberVolume_of_tsupport P q A hA b hb Ω z hz hq ρ hρ hK hS

assert_no_sorry LeanGeometry.Kahler.continuous_lintegral_inducedFiberVolume_of_tsupport
