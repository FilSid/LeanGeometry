module

public import LeanGeometry.Bridges.Kahler.ComplexFrame
public import LeanGeometry.Bridges.Kahler.FormPullbackRestriction
import LeanGeometry.Bridges.Kahler.ComplexTopForm

/-! # Change of tangent parameters in a top form density -/

namespace LeanGeometry.Kahler

open Filter
open scoped Topology

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "V" => (Fin m → ℂ)

/-- Changing complex linear parameters multiplies a pulled-back top form
evaluated on the ordered real frame by the absolute real determinant. -/
public theorem formPullback_eq_abs_det_smul
    (R : Y → Y [⋀^Fin (m + m)]→L[ℝ] ℂ) (A : V ≃L[ℂ] V) {F G : V → Y} {p : V}
    (hF : DifferentiableAt ℝ F (A p)) (he : G =ᶠ[𝓝 p] F ∘ A) :
    (R (G p)) (fun j ↦ fderiv ℝ G p (complexFrame m j)) =
      |(A.toContinuousLinearMap.restrictScalars ℝ).det| •
        (R (F (A p))) (fun j ↦ fderiv ℝ F (A p) (complexFrame m j)) := by
  refine (formPullback_eq_of_comp_eventuallyEq R (A.toContinuousLinearMap.restrictScalars ℝ)
    (F := F) (G := G) (p := p) hF he (complexFrame m)).trans ?_
  exact topForm_comp_complexLinearEquiv rfl
    ((R (F (A p))).compContinuousLinearMap (fderiv ℝ F (A p))) A (complexFrame m)

end LeanGeometry.Kahler
