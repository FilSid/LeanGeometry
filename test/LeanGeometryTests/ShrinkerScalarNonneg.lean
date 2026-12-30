module

import LeanGeometry.Bridges.Kahler.ShrinkerScalarNonneg
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (x : X) :
    0 ≤ hs.positive.realScalar x ∧ 0 ≤ hs.positive.scalar x :=
  ⟨hs.realScalar_nonneg x, hs.scalar_nonneg x⟩

example (hs : IsKahlerRicciShrinker w f a) :
    IsProperMap f ∧ ∀ c, IsCompact {x | f x ≤ c} :=
  ⟨hs.isProperMap hs.scalar_nonneg, hs.isCompact_sublevel hs.scalar_nonneg⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.realScalar_nonneg
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.scalar_nonneg
