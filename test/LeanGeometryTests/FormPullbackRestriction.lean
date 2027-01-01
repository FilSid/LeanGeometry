module

import LeanGeometry.Bridges.Kahler.FormPullbackRestriction
import LeanGeometry.Geometry.Complex.ReflectionPower
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {m k : ℕ} {H : Type*} [Group H] [Finite H]
local notation "E" => (Fin (m + 1) → ℂ)

example {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
    (R : E → E [⋀^Fin k]→L[ℝ] ℂ) (p : D) (v : Fin k → D) :
    ((R (id (p : E))).compContinuousLinearMap (fderiv ℝ (id : E → E) (p : E)))
      (fun i ↦ (v i : E)) =
    ((R (B.normalPower (p : E))).compContinuousLinearMap (fderiv ℝ B.normalPower (p : E)))
      (fun i ↦ (v i : E)) := by
  let L := D.subtypeL.restrictScalars ℝ
  have he : (id : E → E) ∘ L =ᶠ[𝓝 p] B.normalPower ∘ L := by
    refine Eventually.of_forall fun z ↦ ?_
    change (z : E) = B.normalPower (z : E)
    rw [ReflectionCoordinates.normalPower, B.powerMap_subtype, ← B.map_subtype,
      B.e.symm_apply_apply]
  have hd : DifferentiableAt ℝ B.normalPower (L p) :=
    (B.contDiff_normalPower.restrict_scalars ℝ).differentiable (by simp) _
  exact (formPullback_eq_of_comp_eventuallyEq R L (F := id) (p := p)
    differentiableAt_id EventuallyEq.rfl v).symm.trans
      (formPullback_eq_of_comp_eventuallyEq R L hd he v)

assert_no_sorry formPullback_eq_of_comp_eventuallyEq

end LeanGeometry.Kahler
