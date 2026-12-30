module

public import LeanGeometry.Geometry.Kahler.RicciDensity

/-! # The local metric in holomorphic coordinates outside the atlas

Apply the Jacobian transformation law to a map into the target of a
KAWA chart. The new coordinates may come from a local straightening of
a holomorphic vector field without being in the chosen atlas.
-/

public section
namespace LeanGeometry.Kahler

open Matrix KAWA
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- The Hermitian matrix in the new coordinates, with antiholomorphic rows. -/
@[expose] noncomputable def holomorphicPullbackMatrix (w : ↥(closedForms n X))
    (e : Chart n X) (G : V → V) (z : V) : Matrix (Fin n) (Fin n) ℂ :=
  let J := LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap
  Jᴴ * metricMatrix w e (G z) * J

/-- Evaluation of the ambient form on the complex derivatives of the two vectors. -/
theorem holomorphicPullbackMatrix_eval (w : ↥(closedForms n X)) (e : Chart n X)
    (G : V → V) {z : V} (hz : G z ∈ e.val.target) (u v : V) :
    w.val e (G z) ![fderiv ℂ G z u, fderiv ℂ G z v] =
      2 * (star u ⬝ᵥ (holomorphicPullbackMatrix w e G z *ᵥ v)).im := by
  let J := LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap
  have hJ : ∀ v : V, J *ᵥ v = fderiv ℂ G z v := LinearMap.toMatrix'_mulVec _
  rw [metricMatrix_eval w e hz, holomorphicPullbackMatrix, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec (star u) Jᴴ, ← star_mulVec, hJ, hJ]

/-- The same matrix represents the pullback of the real two-form. -/
theorem holomorphicPullbackMatrix_eval_real (w : ↥(closedForms n X)) (e : Chart n X)
    (G : V → V) {z : V} (hz : G z ∈ e.val.target) (hG : DifferentiableAt ℂ G z) (u v : V) :
    (w.val e (G z)).compContinuousLinearMap (fderiv ℝ G z) ![u,v] =
      2 * (star u ⬝ᵥ (holomorphicPullbackMatrix w e G z *ᵥ v)).im := by
  rw [hG.fderiv_restrictScalars ℝ, ← holomorphicPullbackMatrix_eval w e G hz]
  have h : (fderiv ℂ G z).restrictScalars ℝ ∘ ![u,v] =
      ![fderiv ℂ G z u,fderiv ℂ G z v] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (w.val e (G z)) h

/-- The determinant transforms by the squared modulus of the complex
Jacobian, even for a degenerate form or a singular derivative. -/
theorem det_holomorphicPullbackMatrix (w : ↥(closedForms n X)) (e : Chart n X)
    (G : V → V) (z : V) :
    (holomorphicPullbackMatrix w e G z).det =
      (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det : ℂ) *
        (metricMatrix w e (G z)).det := by
  rw [holomorphicPullbackMatrix, det_mul, det_mul, det_conjTranspose,
    Complex.star_def, Complex.normSq_eq_conj_mul_self]
  exact mul_right_comm _ _ _

namespace IsPositiveForm

variable {w : ↥(closedForms n X)}

/-- An invertible complex derivative preserves positivity. -/
theorem holomorphicPullbackMatrix_posDef (hw : IsPositiveForm w) (e : Chart n X)
    (G : V → V) {z : V} (hz : G z ∈ e.val.target) (hi : (fderiv ℂ G z).IsInvertible) :
    (holomorphicPullbackMatrix w e G z).PosDef := by
  apply (hw.posDef e hz).conjTranspose_mul_mul_same
  intro u v huv
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at huv
  exact hi.injective huv

/-- Logarithmic change of density for a positive form, with the Jacobian
correction displayed separately from the original potential. -/
theorem log_det_holomorphicPullbackMatrix (hw : IsPositiveForm w) (e : Chart n X)
    (G : V → V) {z : V} (hz : G z ∈ e.val.target) (hi : (fderiv ℂ G z).IsInvertible) :
    Real.log (holomorphicPullbackMatrix w e G z).det.re =
      Real.log (metricMatrix w e (G z)).det.re +
        Real.log (Complex.normSq (LinearMap.toMatrix' (fderiv ℂ G z).toLinearMap).det) := by
  have h := (Complex.pos_iff.mp (hw.holomorphicPullbackMatrix_posDef e G hz hi).det_pos).1.ne'
  rw [det_holomorphicPullbackMatrix, Complex.re_ofReal_mul] at h ⊢
  rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), add_comm]

end IsPositiveForm
end LeanGeometry.Kahler
