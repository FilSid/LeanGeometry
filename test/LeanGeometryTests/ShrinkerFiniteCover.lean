module

import LeanGeometry.Bridges.Kahler.ShrinkerFiniteCover
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) (t : ℝ) :
    IsProperMap f ∧ BddBelow (Set.range f) ∧ IsCompact {x | f x ≤ t} :=
  ⟨hs.isProperMap_potential, hs.bddBelow_range_potential, hs.isCompact_sublevel_potential t⟩

example (hs : IsKahlerRicciShrinker w f a) (x : X) : Finite (FundamentalGroup X x) :=
  hs.finite_fundamentalGroup x

variable {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {p : Y → X}

example (hs : IsKahlerRicciShrinker w f a) (hp : IsCoveringMap p) (x : X) :
    IsProperMap (f ∘ p) ∧ IsProperMap p ∧ Finite (p ⁻¹' {x}) :=
  ⟨hs.isProperMap_comp_cover hp, hs.isProperMap_cover hp, hs.finite_fiber hp x⟩

-- Transport the same bound and the same sublevel threshold to the cover.
example [PreconnectedSpace X] (hs : IsKahlerRicciShrinker w f a) (hp : IsCoveringMap p) (t : ℝ) :
    BddBelow (Set.range (f ∘ p)) ∧ IsCompact {y | f (p y) ≤ t} :=
  ⟨hs.bddBelow_range_potential.mono (Set.range_comp_subset_range _ _),
    (hs.isProperMap_cover hp).isCompact_preimage (hs.isCompact_sublevel_potential t)⟩

assert_no_sorry IsKahlerRicciShrinker.isProperMap_potential
assert_no_sorry IsKahlerRicciShrinker.bddBelow_range_potential
assert_no_sorry IsKahlerRicciShrinker.isCompact_sublevel_potential
assert_no_sorry IsKahlerRicciShrinker.isProperMap_comp_cover
assert_no_sorry IsKahlerRicciShrinker.isProperMap_cover
assert_no_sorry IsKahlerRicciShrinker.finite_fiber
assert_no_sorry IsKahlerRicciShrinker.finite_fundamentalGroup
