module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Local comparison potentials for the soliton form

The logarithm of the volume density accounts for the Ricci term in
a holomorphic chart. Subtracting it from the shrinker potential gives
a smooth potential on that chart, without choosing a global frame.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- A smooth potential for the Kähler form on every chart target. -/
theorem chart_soliton_potential (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯}
    (hs : hw.ricci + ddC n X f = w) (e : Chart n X) :
    let p := fun z ↦ f (e.val.symm z) - Real.log (metricMatrix w e z).det.re
    ContDiffOn ℝ ∞ p e.val.target ∧ ∀ z, z ∈ e.val.target → localDDC p z = w.val e z := by
  let L := fun z ↦ Real.log (metricMatrix w e z).det.re
  have hL (z : V) (hz : z ∈ e.val.target) : ContDiffAt ℝ ∞ L z :=
    (Complex.reCLM.contDiff.contDiffAt.comp z (metricMatrix_det_contDiffAt w e hz)).log
      (hw.det_pos e hz).ne'
  refine ⟨fun z hz ↦ ((smooth_in_chart f e hz).sub (hL z hz)).contDiffWithinAt, ?_⟩
  intro z hz
  have h := congrArg (fun b : ↥(closedForms n X) ↦ b.val e z) hs
  change hw.ricci.val e z + (ddC n X f).val e z = w.val e z at h
  rw [hw.ricci_apply e hz, ddC_apply f e hz] at h
  change localDDC ((f ∘ e.val.symm) - L) z = _
  rw [localDDC_sub ((smooth_in_chart f e hz).of_le (by simp))
    ((hL z hz).of_le (by simp)), sub_eq_add_neg, add_comm (localDDC _ z)]
  exact h

end LeanGeometry.Kahler.IsPositiveForm
