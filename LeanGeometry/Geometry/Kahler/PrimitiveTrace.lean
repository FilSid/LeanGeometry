module

public import LeanGeometry.Geometry.Kahler.PrimitiveCoefficient
public import LeanGeometry.Geometry.Kahler.MixedDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanGeometry.Geometry.Kahler.PrimitivePencil
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # Schur traces and horizontal variations of mixed densities

In any local frame, multiplying by the volume of the reference metric
removes its denominator. A variation entirely in the horizontal block
contributes exactly the vertical determinant times its ordinary trace.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Matrix
open scoped ComplexOrder

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M(" k ")" => Matrix (Fin k) (Fin k) ℂ

/-- In a local frame the denominator of the mixed density is the
determinant of the reference metric in that same frame. -/
theorem mixedDensity_frame (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n)) :
    mixedDensity w A (e.val.symm z) * (Jᴴ * metricMatrix w e z * J).det.re =
      (mixedDet (fun i ↦ Jᴴ * metricMatrix (A i) e z * J)).re := by
  have hdet : (Jᴴ * metricMatrix w e z * J).det =
      (Complex.normSq J.det : ℂ) * (metricMatrix w e z).det := by
    rw [det_mul,det_mul,det_conjTranspose,Complex.star_def,Complex.normSq_eq_conj_mul_self]
    ring
  rw [hw.mixedDensity_chart A e hz,hdet,
    mixedDet_conjTranspose_mul_mul (fun i ↦ metricMatrix (A i) e z) J,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_left_comm,div_mul_cancel₀ _ (hw.det_pos e hz).ne']

/-- The density tested against d minus one flat factors extracts the
Schur trace in any chosen product frame. -/
theorem mixedDensity_schur (hw : IsPositiveForm w) (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S : Finset (Fin n)) (hS : S.card = d - 1)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A : ↥(closedForms n X)) {H : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hD : D.PosDef) :
    (n.choose S.card : ℝ) * mixedDensity w (fun i ↦ if i ∈ S then Q else A) (e.val.symm z) *
      (Jᴴ * metricMatrix w e z * J).det.re = D.det.re * (H - B * D⁻¹ * Bᴴ).trace.re := by
  rw [mul_assoc,hw.mixedDensity_frame _ e hz J]
  have h := mixedDet_eq_schur_trace σ hd hQ hA hD S hS
  refine Eq.trans ?_ h
  congr 3
  funext i
  split <;> rfl

/-- A purely horizontal variation differentiates only the horizontal
trace. This formula applies to the cutoff Hessian after Stokes. -/
theorem deriv_mixedDensity_schur (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d) (S : Finset (Fin n)) (hS : S.card = d - 1)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (J : M(n))
    (Q A R : ↥(closedForms n X)) {H Z : M(d)} {B : Matrix (Fin d) (Fin r) ℂ} {D : M(r)}
    (hQ : (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0)
    (hA : (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm = fromBlocks H B Bᴴ D)
    (hR : (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = fromBlocks Z 0 0 0)
    (hD : D.PosDef) :
    let F := fun i ↦ if i ∈ S then Q else A
    let L := fun i ↦ if i ∈ S then 0 else R
    (n.choose S.card : ℝ) *
      deriv (fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)) 0 *
      (Jᴴ * metricMatrix w e z * J).det.re = D.det.re * Z.trace.re := by
  intro F L
  let T := (LinearMap.proj (e.val.symm z) : (X → ℝ) →ₗ[ℝ] ℝ).compMultilinearMap (mixedDensity w)
  let f := fun t : ℝ ↦ mixedDensity w (F + t • L) (e.val.symm z)
  have hf : DifferentiableAt ℝ f 0 := (hasDerivAt_multilinear_line T F L 0).differentiableAt
  let c := (n.choose S.card : ℝ)
  let b := (Jᴴ * metricMatrix w e z * J).det.re
  have he (t : ℝ) : c * f t * b =
      D.det.re * ((H - B * D⁻¹ * Bᴴ).trace.re + t * Z.trace.re) := by
    have ha : (Jᴴ * metricMatrix (A + t • R) e z * J).submatrix σ.symm σ.symm =
        fromBlocks (H + t • Z) B Bᴴ D := by
      rw [metricMatrix_add,metricMatrix_smul,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_smul,Matrix.smul_mul]
      change (Jᴴ * metricMatrix A e z * J).submatrix σ.symm σ.symm +
        t • (Jᴴ * metricMatrix R e z * J).submatrix σ.symm σ.symm = _
      rw [hA,hR,fromBlocks_smul,fromBlocks_add,smul_zero,smul_zero,smul_zero,add_zero,
        add_zero,add_zero]
    have h := hw.mixedDensity_schur σ hd S hS e hz J Q (A + t • R) hQ ha hD
    have ht : F + t • L = fun i ↦ if i ∈ S then Q else A + t • R := by
      funext i
      by_cases hi : i ∈ S <;> simp [F,L,hi]
    unfold f
    rw [ht,h,add_sub_right_comm,Matrix.trace_add,Matrix.trace_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  have hl := (hf.hasDerivAt.const_mul c).mul_const b
  have hr := (((hasDerivAt_id' (0 : ℝ)).mul_const Z.trace.re).const_add
    (H - B * D⁻¹ * Bᴴ).trace.re).const_mul D.det.re
  rw [one_mul] at hr
  exact (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (he t).symm)).unique hr

end LeanGeometry.Kahler.IsPositiveForm
