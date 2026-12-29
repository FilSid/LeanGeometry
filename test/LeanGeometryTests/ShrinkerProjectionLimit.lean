module

import LeanGeometry.Bridges.Kahler.ShrinkerProjectionLimit
import Mathlib.Util.AssertNoSorry

/-! The complete shrinker and the Ricci sign suffice for the projection.
A single positive point yields the compactness conclusion of Corollary 1.3. -/

open LeanGeometry.Kahler
open KAWA Matrix Filter Set MeasureTheory Real
open scoped Topology Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      IsProperMap G ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      ∀ e : Chart n X, ∀ᵐ y ∂volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        let P := (metricMatrix w e z)⁻¹ * limUnder atTop (rescaledMetricMatrix w Φ a e z)
        P ^ 2 = P ∧ P.trace = (d : ℂ) :=
  hs.exists_ae_projection hR

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_ae_projection

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V), z ∈ e.val.target ∧
      ∀ v : V, v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X :=
  hs.compactSpace_of_ricci_pos hR hp

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compactSpace_of_ricci_pos

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G p : FunR) (d : ℕ), d ≤ n ∧
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ x, p x = G x / a) ∧ IsProperMap G ∧
      TendstoLocallyUniformly (fun t x ↦ exp (-2 * a * t) * (f (Φ t x) + b)) G atTop ∧
      (∀ x, 0 ≤ G x) ∧ (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      (∀ x, hs.positive.gradientSq G x = 2 * a * G x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
        P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
        hs.positive.chartGradient G e z = P *ᵥ hs.positive.chartGradient f e z :=
  hs.exists_smooth_projection hR

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_smooth_projection
