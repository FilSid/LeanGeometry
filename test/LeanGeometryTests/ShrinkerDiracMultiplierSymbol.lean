module

import LeanGeometry.Geometry.Kahler.DiracMultiplierSymbol
import Mathlib.Util.AssertNoSorry

open KAWA Matrix LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (h : FunC) (u : PolySection hw f) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    (dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)).coeff e z =
      diracSymbol (metricMatrix w e) (h ∘ e.val.symm) z *ᵥ u.coeff e z :=
  dirac_multiplier_sub_coeff h u e hz

variable [CompactSpace X]

example (h : FunC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PolySection hw f) x,
      ((multiplier hw f h u).pair (multiplier hw f h u) x).re ≤ C * (u.pair u x).re :=
  exists_pair_bound_multiplier hw f h

example (h : FunC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : PolySection hw f) x,
      let v := dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)
      (v.pair v x).re ≤ C * (u.pair u x).re :=
  exists_pair_bound_dirac_multiplier_sub hw f h

assert_no_sorry dirac_multiplier_sub_coeff
assert_no_sorry exists_pair_bound_multiplier
assert_no_sorry exists_pair_bound_dirac_multiplier_sub
