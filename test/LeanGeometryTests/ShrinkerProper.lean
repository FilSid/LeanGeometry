module

import LeanGeometry.Bridges.Kahler.ShrinkerProper
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (hR : ∀ x, 0 ≤ hs.positive.scalar x) :
    IsProperMap f :=
  hs.isProperMap hR

example (hs : IsKahlerRicciShrinker w f a) (hR : ∀ x, 0 ≤ hs.positive.scalar x) (t : ℝ) :
    IsCompact {x | f x ≤ t} :=
  hs.isCompact_sublevel hR t

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.isProperMap
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.isCompact_sublevel
