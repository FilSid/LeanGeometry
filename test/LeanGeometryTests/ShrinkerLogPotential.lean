module

import LeanGeometry.Geometry.Kahler.ConeLogPotential
import Mathlib.Util.AssertNoSorry

/-! A bound on dℓ(∇f) gives a uniform lower bound for the drift of ℓ. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    {ι : Type*} [Fintype ι] (h : X → ι → ℂ)
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hn : ∀ x, 0 < ∑ i, ‖h x i‖ ^ 2)
    {C : ℝ} (hC : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ ((fun x ↦ Real.log (∑ i, ‖h x i‖ ^ 2)) ∘ e.val.symm) z
        (hw.chartGradient f e z) ≤ C) :
    ∃ ℓ : FunR, (∀ x, ℓ x = Real.log (∑ i, ‖h x i‖ ^ 2)) ∧
      ∀ x, -C ≤ hw.driftLaplacian f ℓ x := by
  obtain ⟨ℓ, he, hd⟩ := hw.exists_log_potential f h hh hn
  refine ⟨ℓ, he, fun x ↦ le_trans (neg_le_neg ?_) (hd x)⟩
  rw [hw.gradientPair_comm]
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  change fderiv ℝ (ℓ ∘ e.val.symm) (e.val x) (hw.chartGradient f e (e.val x)) ≤ C
  rw [show (ℓ : X → ℝ) = _ from funext he]
  exact hC e _ (e.val.map_source hx)

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_log_potential
