module

import LeanGeometry.Bridges.Kahler.SmoothDistribution
import Mathlib.Util.AssertNoSorry

/-! Empty singular support regularizes the original continuous potential
both locally and on the entire open chart. -/

open LeanGeometry.Kahler MeasureTheory TopologicalSpace Distribution
open scoped Distributions ContDiff

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
variable {U : Opens (EuclideanSpace ℂ (Fin n))} {f : EuclideanSpace ℂ (Fin n) → ℝ}

example (hf : ContinuousOn f U) {x : E} (hx : x ∈ U)
    (h : x ∉ (ofFun U (fun y ↦ (f y : ℂ)) volume ⊤).singularSupport) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_of_notMem_singularSupport hf hx h

example (hf : ContinuousOn f U)
    (h : (ofFun U (fun y ↦ (f y : ℂ)) volume ⊤).singularSupport = ∅) :
    ContDiffOn ℝ ∞ f U :=
  contDiffOn_of_singularSupport_eq_empty hf h

assert_no_sorry LeanGeometry.Kahler.contDiffAt_of_notMem_singularSupport
assert_no_sorry LeanGeometry.Kahler.contDiffOn_of_singularSupport_eq_empty
