module

import LeanGeometry.Geometry.Kahler.DiracPartition
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler LeanGeometry.Kahler.PolySection KAWA
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
local notation "FunC" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯

example [T2Space X] [CompactSpace X] :
    ∃ k : ℕ, ∃ (e : Fin k → Chart n X) (h : Fin k → FunC),
      (∀ i, tsupport (h i : X → ℂ) ⊆ (e i).val.source) ∧ ∀ x, ∑ i, h i x = 1 :=
  exists_multiplier_partition n X

example {ι : Type*} [Fintype ι] (h : ι → FunC) (hsum : ∀ x, ∑ i, h i x = 1)
    (u : PolySection hw f) : ∑ i, multiplier hw f (h i) u = u :=
  sum_multiplier hw f h hsum u

example [CompactSpace X] (h : FunC) (u : PolySection hw f)
    (e : Chart n X) (hh : tsupport (h : X → ℂ) ⊆ e.val.source) :
    HasCompactSupport ((multiplier hw f h u).coeff e) ∧
      tsupport ((multiplier hw f h u).coeff e) ⊆ e.val.target :=
  multiplier_chart_support h u e hh

assert_no_sorry exists_multiplier_partition
assert_no_sorry sum_multiplier
assert_no_sorry multiplier_chart_support
