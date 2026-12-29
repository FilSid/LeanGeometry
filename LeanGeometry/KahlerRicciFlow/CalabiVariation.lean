module

public import LeanGeometry.KahlerRicciFlow.CalabiPair
public import LeanGeometry.KahlerRicciFlow.CalabiTime
import all LeanGeometry.KahlerRicciFlow.CalabiTime
import all LeanGeometry.KahlerRicciFlow.ScalarEvolution

/-!
# Metric variation of the Calabi contraction

Lower the output of a fixed connection tensor along an affine path of
matrices. Differentiating the resulting scalar in two ways identifies
the metric terms of the spatial and temporal evolution formulas.
-/

public section
namespace KAWA
open Matrix Complex Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

private theorem contraction_adjoint {Q : Mat} (hQ : Q.IsHermitian) (M : Mat) (D : Tns) :
    (calabiContraction Q Q Mᴴ D D).re = (calabiContraction Q Q M D D).re := by
  have h : calabiContraction Q Q Mᴴ D D = star (calabiContraction Q Q M D D) := by
    unfold calabiContraction
    rw [Finset.sum_comm]
    simp only [star_sum, star_mul, hQ.apply, ← trace_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [trace_mul_comm Q, mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h, Complex.star_def, Complex.conj_re]

private theorem calabiPair_lower {M : Mat} (hm : IsUnit M.det) (D : Tns) :
    calabiPair M (fun k ↦ M * D k) (fun k ↦ M * D k) =
      (calabiContraction M⁻¹ M⁻¹ Mᴴ D D).re := by
  rw [calabiPair_apply]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_mul, Matrix.mul_assoc _ M⁻¹, Matrix.nonsing_inv_mul_cancel_left M _ hm]

private theorem contraction_const_deriv {M : ℝ → Mat} {G R : Mat}
    (hM : HasDerivAt M (-R) 0) (h0 : M 0 = G) (hG : G.PosDef) (D : Tns) :
    let Q := G⁻¹
    let q := Q * R * Q
    HasDerivAt (fun t ↦ calabiPair (M t) (fun k ↦ M t * D k) (fun k ↦ M t * D k))
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R) D D).re 0 := by
  intro Q q
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (M t).det := by
    have hc : ContinuousAt (fun t ↦ (M t).det) 0 :=
      (continuous_id (X := Mat)).matrix_det.continuousAt.comp hM.continuousAt
    exact (hc.eventually_ne (by rw [h0]; exact hG.det_pos.ne')).mono fun _ ht ↦
      isUnit_iff_ne_zero.mpr ht
  have hi := matrix_inverse_deriv hM hu
  rw [h0, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at hi
  let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
  have hd : HasDerivAt (fun t ↦ (M t)ᴴ) (-R)ᴴ 0 := L.hasFDerivAt.comp_hasDerivAt 0 hM
  have hc := contraction_deriv hi hd (hasDerivAt_const (0 : ℝ) D)
  have hzero (A : Mat) : calabiContraction A A G 0 D = 0 ∧
      calabiContraction A A G D 0 = 0 := by simp [calabiContraction]
  simp only [h0, hG.isHermitian.eq, (hzero _).1, (hzero _).2, add_zero] at hc
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hc
  simp only [Complex.reCLM_apply, Complex.add_re, contraction_adjoint hG.inv.isHermitian] at hr
  simp only [Complex.add_re]
  refine hr.congr_of_eventuallyEq ?_
  exact hu.mono fun t ht ↦ calabiPair_lower ht D

/-- Variation in direction `-R`, including both occurrences of the
lowered index. Only the base point must be positive definite. -/
theorem calabiPair_variation (G : Mat) (hG : G.PosDef) (R : Mat) (D : Tns) :
    let Q := G⁻¹
    let q := Q * R * Q
    fderiv ℝ calabiPair G (-R) (fun k ↦ G * D k) (fun k ↦ G * D k) +
      calabiPair G (fun k ↦ -R * D k) (fun k ↦ G * D k) +
      calabiPair G (fun k ↦ G * D k) (fun k ↦ -R * D k) =
      (calabiContraction q Q G D D + calabiContraction Q q G D D +
        calabiContraction Q Q (-R) D D).re := by
  intro Q q
  let M := fun t : ℝ ↦ G + t • (-R)
  have h0 : M 0 = G := by simp [M]
  have hM : HasDerivAt M (-R) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const (-R)).const_add G
  have hA : HasDerivAt (fun t k ↦ M t * D k) (fun k ↦ -R * D k) 0 := by
    refine hasDerivAt_pi.mpr fun k ↦ ?_
    simpa only [Matrix.mul_zero, add_zero] using! matrix_product_deriv hM (hasDerivAt_const 0 (D k))
  have hB := (contDiffAt_calabiPair (G := M 0) (h0.symm ▸ hG)).differentiableAt (by simp)
  have h := ((hB.hasFDerivAt.comp_hasDerivAt 0 hM).clm_apply hA).clm_apply hA
  have he := h.unique (contraction_const_deriv hM h0 hG D)
  simpa only [Function.comp_apply, h0] using! he

end KAWA
