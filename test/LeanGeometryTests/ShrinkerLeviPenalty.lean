module

import LeanGeometry.Geometry.Kahler.LeviPenalty
import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Util.AssertNoSorry

/-! # The Levi penalty applied to an actual Kähler potential -/

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)

example {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    (hw : IsPositiveForm w) (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (hp : ddC n X φ = w)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hn : Fintype.card ι < n) {L : V → ι → ℂ} (hL : ContDiffAt ℂ 2 L z)
    (A : ℝ) (b : ι → ℂ) :
    ¬IsLocalMax (fun y ↦ φ (e.val.symm y) - A * ∑ i, ‖L y i - b i‖ ^ 2) z := by
  refine not_isLocalMax_of_levi_penalty hn hL ((smooth_in_chart φ e hz).of_le (by simp)) ?_ A b
  intro v hv
  have h := hw e z hz v hv
  rw [← hp, ddC_apply φ e hz] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.not_isLocalMax_of_levi_penalty
