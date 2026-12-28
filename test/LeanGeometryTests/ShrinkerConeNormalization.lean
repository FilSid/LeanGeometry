module

import LeanGeometry.Geometry.Kahler.ConeNormalization
import Mathlib.Util.AssertNoSorry

/-! A shift preserving the same soliton equation and its real gradient. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [PreconnectedSpace X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f φ : FunR)
    (hs : hw.ricci + ddC n X f = w) (hp : ddC n X φ = w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z)
    (hi : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℝ (φ ∘ e.val.symm) z (Complex.I • hw.chartGradient f e z) = 0) :
    ∃ c : ℝ,
      let g : FunR := ContMDiffMap.const c + f
      hw.ricci + ddC n X g = w ∧ ∀ (e : Chart n X) z, z ∈ e.val.target →
        hw.chartGradient g e z = hw.chartGradient f e z ∧
        fderiv ℝ (φ ∘ e.val.symm) z (hw.chartGradient g e z) = 2 * g (e.val.symm z) := by
  obtain ⟨c, h⟩ := hw.exists_add_const_of_invariant_potential f φ hp
    (fun e z hz ↦ (ha e z hz).differentiableAt (by simp)) hi
  exact ⟨c, (congrArg (hw.ricci + ·) h.1).trans hs, h.2⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_add_const_of_invariant_potential
