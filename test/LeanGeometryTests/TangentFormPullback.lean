module

import LeanGeometry.Bridges.Kahler.TangentFormPullback
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "V" => (Fin m → ℂ)

local notation "E" => (Fin (m + 1) → ℂ)

-- Two different linear parametrizations of the same hyperplane.
example {D : Submodule ℂ E} (B C : D ≃L[ℂ] V)
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ) (H : E → Y) (p : V)
    (hH : DifferentiableAt ℝ H (B.symm p : E)) :
    let A := B.symm.trans C
    let F := fun q ↦ H (C.symm q : E)
    let G := fun q ↦ H (B.symm q : E)
    (R (G p)) (fun j ↦ fderiv ℝ G p (complexFrame m j)) =
      |(A.toContinuousLinearMap.restrictScalars ℝ).det| •
        (R (F (A p))) (fun j ↦ fderiv ℝ F (A p) (complexFrame m j)) := by
  intro A F G
  refine formPullback_eq_abs_det_smul R A ?_ ?_
  · let L := (D.subtypeL.comp C.symm.toContinuousLinearMap).restrictScalars ℝ
    have he : L (A p) = (B.symm p : E) := congrArg Subtype.val (C.symm_apply_apply _)
    exact (he.symm ▸ hH : DifferentiableAt ℝ H (L (A p))).comp (A p) L.differentiableAt
  · refine Eventually.of_forall fun q ↦ ?_
    exact congrArg (fun a : D ↦ H a) (C.symm_apply_apply (B.symm q)).symm

assert_no_sorry LeanGeometry.Kahler.formPullback_eq_abs_det_smul

end LeanGeometry.Kahler
