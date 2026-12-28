module

import LeanGeometry.Bridges.Kahler.PrimitiveSection
import Mathlib.Util.AssertNoSorry

/-! # Weak Hessian on all charts from one local section -/

open LeanGeometry.Kahler
open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions Topology Manifold ContDiff ComplexOrder

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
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
    (B : Opens E(d)) (q : Chart n X) (S : V(d) → V(n)) (b : E(d) → ℝ)
    (hS : ∀ x ∈ B, S ((euclideanModelEquiv d).symm x) ∈ q.val.target ∧
      ContDiffAt ℂ 2 S ((euclideanModelEquiv d).symm x))
    (hb : ∀ x ∈ B, g (q.val.symm (S ((euclideanModelEquiv d).symm x))) = b x) :
    let A e z := limUnder atTop (rescaledMetricMatrix w Φ a e z)
    let β := fun x : E(d) ↦
      let u := (euclideanModelEquiv d).symm x
      let J := LinearMap.toMatrix' (fderiv ℂ S u).toLinearMap
      Jᴴ * A q (S u) * J
    (∀ x ∈ B, (β x).PosSemidef) ∧
    (∀ v : V(d), let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (euclideanModelEquiv d v) x * b x) = ∫ x, η x * L x) ∧
    ∀ (e : Chart n X) (D : Opens E(n)) (P : V(n) → V(d)),
      (∀ y ∈ D, let z := (euclideanModelEquiv n).symm y
        z ∈ e.val.target ∧ ContDiffAt ℂ 2 P z ∧ euclideanModelEquiv d (P z) ∈ B ∧
          g (e.val.symm z) = b (euclideanModelEquiv d (P z))) →
      ∀ᵐ y ∂volume.restrict D, let z := (euclideanModelEquiv n).symm y
        let R := LinearMap.toMatrix' (fderiv ℂ P z).toLinearMap
        A e z = Rᴴ * β (euclideanModelEquiv d (P z)) * R :=
  ae_limit_pullback_of_section w Φ ha hU hd hm B q S b hS hb

assert_no_sorry LeanGeometry.Kahler.ae_limit_pullback_of_section
