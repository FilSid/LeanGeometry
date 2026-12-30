module

import LeanGeometry.Bridges.Kahler.ShrinkerCompactTopology
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) : SimplyConnectedSpace X :=
  hs.simplyConnectedSpace_of_compact

example (hs : IsKahlerRicciShrinker w f a) (x : X) (γ : FundamentalGroup X x) : γ = 1 := by
  let := hs.simplyConnectedSpace_of_compact
  exact Subsingleton.elim _ _

assert_no_sorry IsKahlerRicciShrinker.simplyConnectedSpace_of_compact
