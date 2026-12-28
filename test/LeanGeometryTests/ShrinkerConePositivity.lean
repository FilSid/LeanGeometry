module

import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Util.AssertNoSorry

/-! The same argument allows a singular vertex outside the regular manifold. -/

open LeanGeometry.Kahler KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) {f φ : FunR} (Φ : Flow ℝ X)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    (x : X) : deriv (fun s ↦ φ (Φ s x)) 0 = 2 * f x := by
  have h := hw.hasDerivAt_gradient_flow Φ hflow φ (fun y ↦ 2 * f y) hpair x 0
  rw [Φ.map_zero_apply] at h
  exact h.deriv

example {Y : Type*} [TopologicalSpace Y] [T2Space Y] (ι : X → Y) (o : Y)
    (hw : IsPositiveForm w) {f φ : FunR} (Φ : Flow ℝ X)
    (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (hpair : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) = 2 * f (e.val.symm z))
    (hc : ∀ x, Tendsto (fun t ↦ ι (Φ t x)) atBot (𝓝 o))
    {L C : ℝ} (hb : ∀ᶠ y in 𝓝 o, ∀ x, ι x = y → φ x ∈ Icc L C) (x : X) :
    0 ≤ f x ∧ L ≤ φ x ∧ Tendsto (fun t ↦ f (Φ t x)) atBot (𝓝 0) ∧
      (ι x ≠ o → 0 < f x) := by
  have h (y : X) : ∀ᶠ t in atBot, φ (Φ t y) ∈ Icc L C :=
    ((hc y).eventually hb).mono fun t ht ↦ ht _ rfl
  obtain ⟨h₁, h₂, ht, he⟩ := hw.bounds_of_backward_orbits Φ hflow hpair h x
  refine ⟨h₁, h₂, ht, fun hne ↦ h₁.lt_of_ne fun h0 ↦ hne ?_⟩
  have ho := hc x
  simp only [he.mp h0.symm] at ho
  exact tendsto_nhds_unique tendsto_const_nhds ho

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.bounds_of_backward_orbits
