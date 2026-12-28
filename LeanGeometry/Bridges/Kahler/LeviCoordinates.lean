module

public import LeanGeometry.Bridges.Kahler.WeakLevi
public import LeanGeometry.Geometry.Complex.RealModel
public import LeanGeometry.Geometry.Kahler.VolumeRicci
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Directional tests in Euclidean and complex coordinates

The Euclidean real directional sum recovers the value of the Kähler
form on a complex line. Polarization recovers the two-form on arbitrary
pairs. No positivity assumption is needed.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ContDiff

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

private theorem second (f : V → ℝ) {z : V} (hf : ContDiffAt ℝ 2 f z) (v : V) :
    fderiv ℝ (fun y ↦ fderiv ℝ (f ∘ (euclideanModelEquiv n).symm) y (q v)) (q z) (q v) =
    fderiv ℝ (fderiv ℝ f) z v v := by
  have h (y : E) : fderiv ℝ (f ∘ (euclideanModelEquiv n).symm) y (q v) = fderiv ℝ f ((euclideanModelEquiv n).symm y) v := by
    rw [(euclideanModelEquiv n).symm.comp_right_fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, (euclideanModelEquiv n).symm_apply_apply]
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have he : (fun y ↦ fderiv ℝ (f ∘ (euclideanModelEquiv n).symm) y (q v)) =
      (fun w ↦ fderiv ℝ f w v) ∘ (euclideanModelEquiv n).symm := funext h
  rw [he,(euclideanModelEquiv n).symm.comp_right_fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,(euclideanModelEquiv n).symm_apply_apply,(euclideanModelEquiv n).symm_apply_apply,
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv]
  simp

/-- The factor one half in the Euclidean test gives exactly the
evaluation of i∂∂̄ on the pair (v, iv). -/
theorem weakLevi_coordinates {f : V → ℝ} {z : V} (hf : ContDiffAt ℝ 2 f z) (v : V) :
    weakLevi (f ∘ (euclideanModelEquiv n).symm) (q v) (q z) = localDDC f z ![v,I • v] := by
  have hq : I • q v = q (I • v) := rfl
  rw [weakLevi,hq,second f hf,second f hf,localDDC,extDeriv_dC_eq hf]
  simp only [leviValue, smul_smul, I_mul_I, neg_one_smul, map_neg]
  ring

private theorem quad_add {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (u v : V) :
    (star (u+v) ⬝ᵥ (A *ᵥ (u+v))).re =
    (star u ⬝ᵥ (A *ᵥ u)).re + (star v ⬝ᵥ (A *ᵥ v)).re + 2 * (star u ⬝ᵥ (A *ᵥ v)).re := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    ← star_hermitian_pairing hA u v, Complex.star_def,add_re,add_re,add_re,conj_re]
  ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- To identify a classical complex Hessian with a closed real (1,1)
form it suffices to test all Euclidean directions. -/
theorem localDDC_eq_of_weakLevi (w : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {f : V → ℝ} (hf : ContDiffAt ℝ 2 f z)
    (h : ∀ v : V, weakLevi (f ∘ (euclideanModelEquiv n).symm) (q v) (q z) = w.val e z ![v,I • v]) :
    localDDC f z = w.val e z := by
  obtain ⟨A,hA,ha⟩ := (w.property.2.1 e z hz).2.2
  let B := leviMatrix (fderiv ℝ (fderiv ℝ f) z)
  have hB : B.IsHermitian := isHermitian_leviMatrix hf
  have he (v : V) : (star v ⬝ᵥ (B *ᵥ v)).re = (star v ⬝ᵥ (A *ᵥ v)).re := by
    have ht := h v
    rw [weakLevi_coordinates hf,localDDC,extDeriv_dC_apply_I hf,ha,mulVec_smul,
      dotProduct_smul,smul_eq_mul,I_mul_im] at ht
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ht
  have hr (u v : V) : (star u ⬝ᵥ (B *ᵥ v)).re = (star u ⬝ᵥ (A *ᵥ v)).re := by
    have ht := he (u+v)
    rw [quad_add hB,quad_add hA,he u,he v] at ht
    linarith
  have hi (u v : V) : localDDC f z ![u,v] = w.val e z ![u,v] := by
    have ht := hr u (I • v)
    rw [mulVec_smul,mulVec_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,I_mul_re,I_mul_re,neg_inj] at ht
    rw [localDDC,extDeriv_dC_eq hf,ha,← dotProduct_leviMatrix,ht]
  refine ContinuousAlternatingMap.ext fun p ↦ ?_
  rw [show p = ![p 0,p 1] from funext fun i ↦ by fin_cases i <;> rfl]
  exact hi _ _

end LeanGeometry.Kahler
