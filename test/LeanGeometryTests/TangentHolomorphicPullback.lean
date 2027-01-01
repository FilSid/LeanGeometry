module

import LeanGeometry.Bridges.Kahler.TangentHolomorphicPullback
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Util.AssertNoSorry

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

assert_no_sorry LeanGeometry.Kahler.formPullback_eq_abs_det_smul_of_hasFDerivAt

local notation "U" => (Fin 1 → ℂ)

example (R : U → U [⋀^Fin (1 + 1)]→L[ℝ] ℂ) :
    let A : U → U := fun z ↦ z * z
    R (A 0) (fun j ↦ fderiv ℝ A 0 (complexFrame 1 j)) = 0 := by
  intro A
  have hA : HasFDerivAt A (0 : U →L[ℂ] U) 0 := by
    have h := hasFDerivAt_id (𝕜 := ℂ) (0 : U)
    simpa [A] using h.mul h
  rw [formPullback_eq_abs_det_smul_of_hasFDerivAt R (F := id) (G := A)
    hA differentiableAt_id .rfl]
  have hr : Module.finrank ℝ U ≠ 0 := Module.finrank_pos.ne'
  simp [ContinuousLinearMap.det, hr]

end LeanGeometry.Kahler
