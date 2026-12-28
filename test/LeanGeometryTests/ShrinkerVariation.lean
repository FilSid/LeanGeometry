module

import LeanGeometry.Geometry.Kahler.GradientVariation
import Mathlib.Util.AssertNoSorry

/-! First variation on a regular chart of a normalized shrinking soliton. -/

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, E), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (e : Chart n X)
    (γ U V : ℝ → E) {t : ℝ} (ht : γ t ∈ e.val.target)
    (hγ : HasDerivAt γ (hw.chartGradient f e (γ t)) t)
    (hU : HasDerivAt U (fderiv ℝ (hw.chartGradient f e) (γ t) (U t)) t)
    (hV : HasDerivAt V (fderiv ℝ (hw.chartGradient f e) (γ t) (V t)) t)
    (hs : hw.ricci + ddC n X f = w) :
    HasDerivAt (fun s ↦ w.val e (γ s) ![U s, V s])
      (2 * (w.val e (γ t) ![U t, V t] - hw.ricci.val e (γ t) ![U t, V t])) t := by
  have h := hw.hasDerivAt_pairing f e γ U V ht hγ hU hV
  have hh : hw.ricci.val e (γ t) ![U t, V t] + (ddC n X f).val e (γ t) ![U t, V t] =
      w.val e (γ t) ![U t, V t] :=
    congrArg (fun a : ↥(closedForms n X) ↦ a.val e (γ t) ![U t, V t]) hs
  have hd : (ddC n X f).val e (γ t) ![U t, V t] =
      w.val e (γ t) ![U t, V t] - hw.ricci.val e (γ t) ![U t, V t] := by
    rw [eq_sub_iff_add_eq, add_comm, hh]
  rw [hd] at h
  exact h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_pairing
