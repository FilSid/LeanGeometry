module

import LeanGeometry.Geometry.Kahler.RicciSign
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = s)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let R := metricMatrix hs.positive.ricci e z
    let P := (metricMatrix w e z)⁻¹ * R
    P ^ 2 = (a : ℂ) • P ∧ R.PosSemidef :=
  hs.ricci_projection_of_constant_scalar hc e hz

example (hs : IsKahlerRicciShrinker w f a) (hc : ∃ c : ℝ, ∀ x, hs.positive.scalar x = c) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V,
      0 ≤ hs.positive.ricci.val e z ![v,Complex.I • v] := by
  obtain ⟨c,hc⟩ := hc
  exact fun e _ hz v ↦ hs.ricci_nonneg_of_constant_scalar hc e hz v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_projection_of_constant_scalar
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar
