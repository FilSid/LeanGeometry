module

import LeanGeometry.Bridges.Kahler.RescaledPotentialGrowthCompact
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Matrix MeasureTheory Filter Set Real
open scoped Manifold ContDiff ComplexOrder Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v])
    (b : ℝ) (G : X → ℝ) (hproper : IsProperMap G)
    (hlim : ∀ x, Tendsto (fun s ↦ exp (-2 * a * s) * (f (Φ s x) + b)) atTop (𝓝 (G x)))
    {d : ℕ} (hae : ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * limUnder atTop (rescaledMetricMatrix w Φ a e z)
      P ^ 2 = P ∧ P.trace = (d : ℂ)) : CompactSpace X :=
  hs.compactSpace_of_ae_projection hR Φ hγ hreg hp b G hproper hlim hae

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_ae_projection
