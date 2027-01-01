module

public import TauCeti.Analysis.Complex.TorusIntegral
import Mathlib.Analysis.Analytic.Constructions

/-! # Analytic dependence of weighted torus integrals -/

namespace LeanGeometry

open Metric Set

variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y]
local notation "E" => (Fin n → ℂ)

/-- A jointly analytic kernel paired with analytic boundary data gives an
analytic function of the parameter. Both hypotheses are local along the torus. -/
public theorem analyticAt_torusIntegral_smul_of_pos
    {c : E} {R : Fin n → ℝ} {p : Y} {K : Y × E → ℂ} {f : E → ℂ}
    (hR : ∀ i, 0 < R i)
    (hK : ∀ w ∈ univ.pi (fun i ↦ sphere (c i) (R i)), AnalyticAt ℂ K (p, w))
    (hf : ∀ w ∈ univ.pi (fun i ↦ sphere (c i) (R i)), AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun y ↦ ∯ w in T(c, R), K (y, w) • f w) p := by
  refine TauCeti.analyticAt_torusIntegral (f := fun q ↦ K q • f q.2) ?_
  intro w hw
  have hm : w ∈ univ.pi (fun i ↦ sphere (c i) (R i)) := by
    intro i _
    simpa only [abs_of_pos (hR i)] using hw i trivial
  exact (hK w hm).smul ((hf w hm).comp analyticAt_snd)

end LeanGeometry
