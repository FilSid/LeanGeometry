module

import LeanGeometry.Geometry.Kahler.ConeDrift
import Mathlib.Util.AssertNoSorry
import Mathlib.Tactic.Linarith

/-! The two drifts use the same additive shift and the same constant d. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) :
    hw.driftLaplacian f φ (e.val.symm z) =
      2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X φ) e z).trace.re -
        fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient f e z) := by
  rw [hw.driftLaplacian_apply f φ e hz, hw.gradientPair_comm, hw.gradientPair_apply φ f e hz]

example [PreconnectedSpace X] (hw : IsPositiveForm w) {f φ : FunR}
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0) :
    ∃ c d : ℝ, ∀ x,
      hw.gradientPair φ f x = 2 * (c + f x) ∧
      hw.driftLaplacian f φ x = 2 * n - 2 * (c + f x) ∧
      hw.driftLaplacian f f x = (2 * n - d) - 2 * (c + f x) ∧
      hw.driftLaplacian f (φ - f) x = d := by
  obtain ⟨c, d, h, hd⟩ := hw.exists_const_driftLaplacian hs hp ha hi
  refine ⟨c, d, fun x ↦ ⟨h x, ?_, ?_, hd x⟩⟩
  · rw [hw.driftLaplacian_of_potential f hp, h]
  have he := hd x
  rw [hw.driftLaplacian_sub, hw.driftLaplacian_of_potential f hp, h] at he
  linarith only [he]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_sub
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_driftLaplacian_self
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.driftLaplacian_of_potential
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_const_driftLaplacian
