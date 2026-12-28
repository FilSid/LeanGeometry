module

import LeanGeometry.Geometry.Kahler.ReebFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter
open scoped ContDiff Manifold Topology

variable {X : Type*} [TopologicalSpace X]


variable {n : ℕ} [ChartedSpace (Fin n → ℂ) X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) {f : FunR} (P : Flow ℂ X)
    (hP : ∀ (t : ℂ) (e g : Chart n X) z, z ∈ e.val.target →
      P t (e.val.symm z) ∈ g.val.source →
      ContDiffAt ℂ ω (fun p : ℂ × V ↦ g.val (P p.1 (e.val.symm p.2))) (t,z))
    (hξ : ∀ x (e : Chart n X), x ∈ e.val.source →
      HasDerivAt (fun t : ℝ ↦ e.val (P (t * Complex.I) x))
        (Complex.I • hw.chartGradient f e (e.val x)) 0) :
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) ∧
    (∀ x t (e : Chart n X), realTime P t x ∈ e.val.source →
      HasDerivAt (fun u ↦ e.val (realTime P u x))
        (hw.chartGradient f e (e.val (realTime P t x))) t) ∧
    ∀ (t : ℝ) (e g : Chart n X) z, z ∈ e.val.target →
      realTime P t (e.val.symm z) ∈ g.val.source →
      let B := fun u ↦ g.val ∘ realTime P u ∘ e.val.symm
      ContDiffAt ℂ 2 (B t) z ∧ ContDiffAt ℝ 2 (Function.uncurry B) (t,z) := by
  exact hw.gradient_of_reeb_action P hP hξ

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradient_of_reeb_action
assert_no_sorry LeanGeometry.Kahler.realTime
