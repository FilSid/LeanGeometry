module

import LeanGeometry.Geometry.Kahler.RicciInvariant
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = s)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let U := hs.positive.chartGradient f e
    let R := hs.positive.ricci.val e
    R z ![U z,v] = 0 ∧
      fderiv ℝ R z (U z) ![u,v] + R z ![fderiv ℝ U z u,v] + R z ![u,fderiv ℝ U z v] = 0 :=
  ⟨hs.ricci_gradient_eq_zero hc e hz v, (hs.ricci_cartan hc e hz u v).symm⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_gradient_eq_zero
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.ricci_cartan
