module

import LeanGeometry.Geometry.Kahler.RicciSign
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

variable [T3Space X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} (hs : IsKahlerRicciShrinker w f a)

open Matrix
open scoped ComplexOrder
variable [PreconnectedSpace X] {s : ℝ}
example (hconst : ∀ x, hs.positive.scalar x = s)
    (e : Chart n X) (z : Vec) (hz : z ∈ e.val.target) :
    let R := metricMatrix hs.positive.ricci e z
    let Q := (metricMatrix w e z)⁻¹ * R
    Q ^ 2 = (a : ℂ) • Q ∧ R.PosSemidef :=
  hs.ricci_projection_of_constant_scalar hconst e hz

example (hconst : ∃ c, ∀ x, hs.positive.scalar x = c) :
    ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Vec,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v] := by
  obtain ⟨c, hc⟩ := hconst
  exact fun e _ hz v ↦ hs.ricci_nonneg_of_constant_scalar hc e hz v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_projection_of_constant_scalar
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar
