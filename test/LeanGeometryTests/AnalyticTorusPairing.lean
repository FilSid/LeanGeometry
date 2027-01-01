module

import LeanGeometry.Analysis.AnalyticTorusPairing
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry

open Metric Set

variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y]
local notation "E" => (Fin n → ℂ)

assert_no_sorry analyticAt_torusIntegral_smul_of_pos

example {c : E} {R : Fin n → ℝ} {f : E → ℂ} (hR : ∀ i, 0 < R i)
    (hf : ∀ w ∈ univ.pi (fun i ↦ sphere (c i) (R i)), AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun y : E ↦ ∯ w in T(c, R), (∏ i, (w i - y i))⁻¹ • f w) c := by
  refine analyticAt_torusIntegral_smul_of_pos
    (K := fun q : E × E ↦ (∏ i, (q.2 i - q.1 i))⁻¹) hR ?_ hf
  intro w hw
  have hd : AnalyticAt ℂ (fun q : E × E ↦ ∏ i, (q.2 i - q.1 i)) (c, w) := by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_pi_iff.1 analyticAt_snd i).sub (analyticAt_pi_iff.1 analyticAt_fst i)
  exact hd.inv (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    sub_ne_zero.mpr (ne_of_mem_sphere (hw i trivial) (hR i).ne'))

end LeanGeometry
