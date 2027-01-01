module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic dependence on the center of a translated circle -/

namespace LeanGeometry

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {c v : E} {r : ℝ}

/-- Analyticity along the circle suffices for the Cauchy integral to depend
analytically on its center, even when the integrand has singularities inside. -/
public theorem analyticAt_circleIntegral_inv_smul_add_smul {f : E → ℂ}
    (hr : 0 < r) (hf : ∀ t ∈ sphere (0 : ℂ) r, AnalyticAt ℂ f (c + t • v)) :
    AnalyticAt ℂ (fun y ↦ ∮ t in C(0, r), t⁻¹ • f (y + t • v)) c := by
  refine TauCeti.analyticAt_circleIntegral (f := fun q : E × ℂ ↦ q.2⁻¹ • f (q.1 + q.2 • v)) ?_
  intro t ht
  rw [abs_of_pos hr] at ht
  have ha : AnalyticAt ℂ (fun q : E × ℂ ↦ q.1 + q.2 • v) (c, t) :=
    analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  exact (analyticAt_snd.inv (ne_of_mem_sphere ht hr.ne')).smul ((hf t ht).comp_of_eq ha rfl)

end LeanGeometry
