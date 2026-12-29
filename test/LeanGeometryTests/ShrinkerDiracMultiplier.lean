module

import LeanGeometry.Geometry.Kahler.DiracMultiplier
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

noncomputable example (h : FunC) : PolySection hw f →ₗ[ℂ] PolySection hw f := multiplier hw f h

example (h : FunC) (u : PolySection hw f) (e : Chart n X) (z : V) :
    (multiplier hw f h u).coeff e z = h (e.val.symm z) • u.coeff e z :=
  multiplier_coeff h u e z

example (h : FunC) {b : ℕ} {u : PolySection hw f}
    (hu : u ∈ grade hw f b) : multiplier hw f h u ∈ grade hw f b :=
  multiplier_mem_grade h hu

example (h k : FunC) : Commute (multiplier hw f h) (multiplier hw f k) :=
  multiplier_comm hw f h k

example {ι : Type*} [Fintype ι] (h k : ι → FunC)
    (hsum : ∀ x, ∑ i, h i x * k i x = 1) :
    (∑ i, (multiplier hw f (h i)).comp (multiplier hw f (k i))) = 1 :=
  sum_multiplier_comp hw f h k hsum

assert_no_sorry multiplier
assert_no_sorry multiplier_coeff
assert_no_sorry multiplier_mem_grade
assert_no_sorry multiplier_comm
assert_no_sorry sum_multiplier_comp
