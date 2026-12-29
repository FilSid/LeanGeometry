module

import LeanGeometry.Bridges.Kahler.DiracMultiplierNorm
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler LeanGeometry.Kahler.PolySection
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖multiplier hw f h u‖ ≤ C * ‖u‖ :=
  exists_bound_multiplier hw f h

example (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖dirac hw f (multiplier hw f h u) - multiplier hw f h (dirac hw f u)‖ ≤
      C * ‖u‖ :=
  exists_bound_dirac_multiplier_sub hw f h

noncomputable example (h : FunC) : PolySection hw f →L[ℂ] PolySection hw f :=
  multiplierCLM hw f h

noncomputable example (b : ℕ) (h : FunC) : ↥(grade hw f b) →L[ℂ] ↥(grade hw f b) :=
  gradeMultiplier hw f b h

example (h : FunC) (u : PolySection hw f) : multiplierCLM hw f h u = multiplier hw f h u :=
  multiplierCLM_apply h u

example (b : ℕ) (h : FunC) (u : ↥(grade hw f b)) :
    (gradeMultiplier hw f b h u).val = multiplier hw f h u.val :=
  gradeMultiplier_apply b h u

example (b : ℕ) (h k : FunC) :
    Commute (gradeMultiplier hw f b h) (gradeMultiplier hw f b k) :=
  gradeMultiplier_comm hw f b h k

example (b : ℕ) {ι : Type*} [Fintype ι] (h k : ι → FunC)
    (hsum : ∀ x, ∑ i, h i x * k i x = 1) :
    ∑ i, (gradeMultiplier hw f b (h i)).comp (gradeMultiplier hw f b (k i)) = 1 :=
  sum_gradeMultiplier_comp hw f b h k hsum

example (b : ℕ) (h : FunC) :
    ∃ C : ℝ, ∀ u, ‖gradeDirac hw f b (gradeMultiplier hw f b h u) -
      gradeMultiplier hw f ((b + 1) % 2) h (gradeDirac hw f b u)‖ ≤ C * ‖u‖ :=
  exists_bound_gradeDirac_multiplier_sub hw f b h

assert_no_sorry exists_bound_multiplier
assert_no_sorry exists_bound_dirac_multiplier_sub
assert_no_sorry multiplierCLM
assert_no_sorry gradeMultiplier
assert_no_sorry multiplierCLM_apply
assert_no_sorry gradeMultiplier_apply
assert_no_sorry gradeMultiplier_comm
assert_no_sorry sum_gradeMultiplier_comp
assert_no_sorry exists_bound_gradeDirac_multiplier_sub
