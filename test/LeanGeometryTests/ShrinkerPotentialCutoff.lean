module

import LeanGeometry.Geometry.Kahler.PotentialCutoff
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Real Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (F : FunR) (hF : ∀ t, IsCompact {x | F x ≤ t}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ (χ : FunR) (δ : X → ℝ),
      HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, F x ≤ R → χ x = 1) ∧ (∀ x, 2 * R ≤ F x → χ x = 0) ∧
      (∀ x, 0 ≤ δ x ∧ δ x ≤ C / R ∧ (F x < R ∨ 2 * R < F x → δ x = 0)) ∧
      ∀ (p : FunR) x, hw.gradientPair χ p x = -δ x * hw.gradientPair F p x := by
  exact hw.exists_potential_cutoffs F hF

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_potential_cutoffs
