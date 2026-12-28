module

import LeanGeometry.Geometry.Kahler.ChartSolitonPotential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

example (hw : IsPositiveForm w) {f : C^∞⟮𝓘(ℝ, V), X; ℝ⟯}
    (hs : hw.ricci + ddC n X f = w) (e : Chart n X) :
    let p := fun z ↦ f (e.val.symm z) - Real.log (metricMatrix w e z).det.re
    ContDiffOn ℝ 2 p e.val.target ∧ ∀ z, z ∈ e.val.target → localDDC p z = w.val e z :=
  ⟨(hw.chart_soliton_potential hs e).1.of_le (by simp), (hw.chart_soliton_potential hs e).2⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chart_soliton_potential
