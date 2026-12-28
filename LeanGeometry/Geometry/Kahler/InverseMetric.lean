module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.ChartRepresentative

/-! # Smooth inverse coefficients on a noncompact chart

Use the cofactor argument of KAWA.metricMatrix_inv_smooth on the
Euclidean test domain. Only the pointwise positive form is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ContDiff Manifold ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)

/-- Each entry of the inverse Hermitian matrix is smooth in the original chart. -/
theorem IsPositiveForm.contDiffAt_inverse_metric_entry (hw : IsPositiveForm w) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ i j) z := by
  have hinv := (metricMatrix_det_contDiffAt w e hz).inv (hw.posDef e hz).det_pos.ne'
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    adjugate_apply]
  refine hinv.mul ?_
  simp only [det_apply']
  refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun k _ ↦ ?_)
  by_cases h : σ k = j
  · simp only [updateRow_apply, h, ite_true]
    exact contDiffAt_const
  simp only [updateRow_apply, ite_eq_right h]
  exact metricMatrix_entry_smooth w e hz (σ k) k

/-- The inverse metric gives smooth positive definite coefficients
on the Euclidean chart, regardless of global completeness or compactness. -/
theorem IsPositiveForm.contDiffOn_inverse_metric (hw : IsPositiveForm w) (e : Chart n X) :
    let A := fun y ↦ (metricMatrix w e ((euclideanModelEquiv n).symm y))⁻¹
    let U := potentialDomain e ⊤
    (∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) U) ∧ ∀ y ∈ U, (A y).PosDef := by
  intro A U
  refine ⟨?_,fun _ hy ↦ (hw.posDef e hy.1).inv⟩
  intro i j y hy
  exact ((hw.contDiffAt_inverse_metric_entry e hy.1 i j).comp y
    (euclideanModelEquiv n).symm.contDiff.contDiffAt).contDiffWithinAt

end LeanGeometry.Kahler
