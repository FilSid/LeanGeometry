module

import LeanGeometry.Analysis.AnalyticCircleAverage
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {c v : E} {r : ℝ}

assert_no_sorry analyticAt_circleIntegral_inv_smul_add_smul

example (L : E →L[ℂ] ℂ) (hc : L c = 0) (hv : L v ≠ 0) (hr : 0 < r) :
    AnalyticAt ℂ (fun y ↦ ∮ t in C(0, r), t⁻¹ • (L (y + t • v))⁻¹) c := by
  refine analyticAt_circleIntegral_inv_smul_add_smul (f := fun z ↦ (L z)⁻¹) hr ?_
  intro t ht
  refine (L.analyticAt _).inv ?_
  rw [map_add, map_smul, hc, zero_add, smul_eq_mul]
  exact mul_ne_zero (ne_of_mem_sphere ht hr.ne') hv

end LeanGeometry
