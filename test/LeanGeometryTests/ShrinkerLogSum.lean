module

import LeanGeometry.Geometry.Kahler.LogSumSquares
import Mathlib.Util.AssertNoSorry

/-! Chartwise logarithmic representations give nonnegative metric trace. -/

open LeanGeometry.Kahler KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {ι : Type*} [Fintype ι] {h : V → ι → ℂ}
    (hh : ContDiffAt ℂ ω h z) (hne : h z ≠ 0)
    (he : p ∘ e.val.symm =ᶠ[𝓝 z] fun y ↦ Real.log (∑ i, ‖h y i‖ ^ 2)) :
    0 ≤ ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re := by
  apply hw.trace_nonneg_of_nonneg _ e hz
  intro v
  rw [ddC_apply p e hz]
  change 0 ≤ localDDC (p ∘ e.val.symm) z ![v, Complex.I • v]
  rw [localDDC_congr he]
  exact localDDC_log_sum_sq_nonneg hh hne v

assert_no_sorry LeanGeometry.Kahler.localDDC_log_sum_sq_nonneg
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.trace_nonneg_of_nonneg
