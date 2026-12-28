module

import LeanGeometry.Bridges.Kahler.PrimitiveBlocks
import Mathlib.Util.AssertNoSorry

/-! # The horizontal weak Hessian on a product chart -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
local notation "V(" k ")" => (Fin k → ℂ)
local notation "E(" k ")" => EuclideanSpace ℂ (Fin k)

example (w : ↥(closedForms n X)) (Φ : Flow ℝ X)
    {a : ℝ} (ha : 0 < a) {U : ℝ → X → ℝ} {g : X → ℝ}
    (hU : TendstoLocallyUniformly U g atTop)
    (hd : ∀ (s : ℝ) (e : Chart n X) z, z ∈ e.val.target →
      ContDiffAt ℝ 2 (U s ∘ e.val.symm) z ∧ ∀ u v,
        Real.exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
          Real.exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U s ∘ e.val.symm) z ![u,v])
    (hm : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      let H (t : ℝ) := Real.exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (I • v)
      Antitone H ∧ ∀ t, 0 ≤ H t)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (D : Opens E(n)) (B : Opens E(d))
    (e q : Chart n X) (P : V(n) → V(n)) (S : V(d) → V(n)) (b : E(d) → ℝ)
    (hP : ∀ y ∈ D, P ((euclideanModelEquiv n).symm y) ∈ e.val.target ∧
      ContDiffAt ℂ 2 P ((euclideanModelEquiv n).symm y))
    (hS : ∀ x ∈ B, S ((euclideanModelEquiv d).symm x) ∈ q.val.target ∧
      ContDiffAt ℂ 2 S ((euclideanModelEquiv d).symm x))
    (hb : ∀ x ∈ B, g (q.val.symm (S ((euclideanModelEquiv d).symm x))) = b x)
    (he : ∀ y ∈ D, let z := (euclideanModelEquiv n).symm y
      let x := euclideanModelEquiv d (horizontalProjection σ z)
      x ∈ B ∧ g (e.val.symm (P z)) = b x) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let β := fun x : E(d) ↦
      let u := (euclideanModelEquiv d).symm x
      let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
      Jᴴ * A q (S u) * J
    (∀ x ∈ B, (β x).PosSemidef) ∧
    (∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (euclideanModelEquiv d v) x * b x) = ∫ x, η x * L x) ∧
    ∀ᵐ y ∂volume.restrict D, let z := (euclideanModelEquiv n).symm y
      let x := euclideanModelEquiv d (horizontalProjection σ z)
      let J := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
      (Jᴴ * A e (P z) * J).submatrix σ.symm σ.symm = fromBlocks (β x) 0 0 0 :=
  ae_horizontal_of_eqOn w Φ ha hU hd hm σ D B e q P S b hP hS hb he

assert_no_sorry LeanGeometry.Kahler.ae_horizontal_of_eqOn
