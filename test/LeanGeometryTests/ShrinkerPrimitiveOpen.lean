module

import LeanGeometry.Geometry.Kahler.ComponentPotential
import Mathlib.Util.AssertNoSorry

/-! # Closed forms on open submanifolds -/

open KAWA TopologicalSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    (α : ↥(closedForms n X)) (U : Opens X) [hU : Nonempty U]

noncomputable example : ↥(closedForms n U) := restrictClosed α U

assert_no_sorry KAWA.restrictClosed

example (e : Chart n U) (f : Chart n X)
    (hef : e.val = f.val.subtypeRestr hU) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    (restrictClosed α U).val e z = α.val f z :=
  restrictClosed_chart α e f hef hz

assert_no_sorry KAWA.restrictClosed_chart
