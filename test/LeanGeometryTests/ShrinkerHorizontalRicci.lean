module

import LeanGeometry.Bridges.Kahler.HorizontalRicci
import Mathlib.Util.AssertNoSorry

/-! The same direction has zero initial Ricci curvature and zero Ricci
curvature after transport by the chosen gradient flow. -/

open LeanGeometry.Kahler Filter KAWA Matrix Real Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (Φ : Flow ℝ X) (hγ : ∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hd : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
local notation "V" => (Fin n → ℂ)

include hR hγ hd

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V)
    (heq : (star v ⬝ᵥ (limUnder atTop (rescaledMetricMatrix w Φ a e z) *ᵥ v)).re =
      (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re) :
    hs.positive.ricci.val e z ![v, Complex.I • v] = 0 ∧
    metricMatrix hs.positive.ricci e z *ᵥ v = 0 ∧
    (∀ u : V, hs.positive.ricci.val e z ![v, u] = 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      exp (-2 * a * t) * pullbackPairing w (Φ t) e z v (Complex.I • v) =
        w.val e z ![v, Complex.I • v] ∧
      pullbackPairing hs.positive.ricci (Φ t) e z v (Complex.I • v) = 0 :=
  ⟨hs.ricci_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq,
    hs.ricci_mulVec_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq,
    hs.ricci_mixed_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq,
    hs.pullback_ricci_eq_zero_of_limit_eq hR Φ hγ hd e hz v heq⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.pullback_ricci_eq_zero_of_limit_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_eq_zero_of_limit_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_mulVec_eq_zero_of_limit_eq
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_mixed_eq_zero_of_limit_eq
