module

public import LeanGeometry.Geometry.Kahler.FiberVarianceAcceleration
public import LeanGeometry.Geometry.Kahler.FiberVarianceCommutator

/-! # Local Bochner differentiation with an arbitrary log density

The divergence of the antiholomorphic derivative applied to the
field itself relates the derivative of the first divergence, the
Levi form of the weight, and a quadratic derivative term.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Topology ComplexConjugate

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

private theorem divergence_sum (L : V → ℝ) {Z : Fin n → V → V} {z : V}
    (hZ : ∀ i, DifferentiableAt ℝ (Z i) z) :
    fiberDivergence L (fun y ↦ ∑ i, Z i y) z = ∑ i, fiberDivergence L (Z i) z := by
  have hd (v : V) : wirtinger (fun y ↦ ∑ i, Z i y) z v = ∑ i, wirtinger (Z i) z v := by
    unfold wirtinger
    rw [fderiv_fun_sum (fun i _ ↦ hZ i)]
    simp only [_root_.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [fiberDivergence, hd, Finset.sum_add_distrib, map_sum, Finset.sum_apply]
  rw [Finset.sum_comm]

private theorem acceleration_eq_sum {Z : V → V} {z : V} (hZ : DifferentiableAt ℝ Z z) :
    barAcceleration Z z = ∑ i, conj (Z z i) • wirtingerBar Z z (Pi.single i 1) := by
  funext j
  let f := fun y ↦ Z y j
  have he (v : V) : wirtingerBar Z z v j = wirtingerBar f z v :=
    (wirtingerBar_comp_clm (ContinuousLinearMap.proj j : V →L[ℂ] ℂ) hZ v).symm
  rw [barAcceleration, he, ← barCoeffs_dotProduct, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (conj (Z z i) * ·) (he (Pi.single i 1)).symm

private theorem derivative_term {Z : V → V} {z : V} (hZ : DifferentiableAt ℝ Z z) :
    (∑ j, star (barCoeffs (fun y ↦ Z y j) z) ⬝ᵥ wirtingerBar Z z (Pi.single j 1)) =
      (barJacobian Z z * (barJacobian Z z)ᵀᴴ).trace := by
  have he (v : V) (j : Fin n) : wirtingerBar (fun y ↦ Z y j) z v = wirtingerBar Z z v j :=
    wirtingerBar_comp_clm (ContinuousLinearMap.proj j : V →L[ℂ] ℂ) hZ v
  simp only [trace, diag_apply, Matrix.mul_apply, barJacobian, of_apply, conjTranspose_apply,
    transpose_apply, dotProduct, Pi.star_apply, barCoeffs, he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Local Bochner identity before integration. It applies to any
twice differentiable field, without a gradient assumption. -/
theorem fiberDivergence_barAcceleration {L : V → ℝ} {Z : V → V} {z : V}
    (hL : ContDiffAt ℝ 2 L z) (hZ : ContDiffAt ℝ 2 Z z) :
    fiberDivergence L (barAcceleration Z) z =
      star (Z z) ⬝ᵥ barCoeffs (fiberDivergence L Z) z -
      star (Z z) ⬝ᵥ (leviMatrix (fderiv ℝ (fderiv ℝ L) z) *ᵥ Z z) +
      (barJacobian Z z * (barJacobian Z z)ᵀᴴ).trace := by
  let W (i : Fin n) (y : V) := wirtingerBar Z y (Pi.single i 1)
  let Y (i : Fin n) (y : V) := conj (Z y i) • W i y
  have hd := hZ.differentiableAt (by simp)
  have hw (i : Fin n) : DifferentiableAt ℝ (W i) z := by
    have hp := (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    let v : V := Pi.single i 1
    exact ((hp.clm_apply (differentiableAt_const v)).add
      ((hp.clm_apply (differentiableAt_const (I • v))).const_smul I)).const_smul (2 : ℂ)⁻¹
  have hy (i : Fin n) : DifferentiableAt ℝ (Y i) z :=
    (conjCLE.toContinuousLinearMap.differentiableAt.comp z
      (differentiableAt_pi.mp hd i)).smul (hw i)
  have he : barAcceleration Z =ᶠ[𝓝 z] fun y ↦ ∑ i, Y i y :=
    (hZ.eventually (by simp)).mono fun _ h ↦ acceleration_eq_sum (h.differentiableAt (by simp))
  have h : fiberDivergence L (barAcceleration Z) z = ∑ i, fiberDivergence L (Y i) z := by
    rw [← divergence_sum L hy]
    simp only [fiberDivergence, wirtinger, he.fderiv_eq (𝕜 := ℝ), he.self_of_nhds]
  rw [h, ← derivative_term hd, dotProduct, dotProduct,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : fiberDivergence L (Y i) z = conj (Z z i) * fiberDivergence L (W i) z +
      star (barCoeffs (fun y ↦ Z y i) z) ⬝ᵥ W i z :=
    fiberDivergence_conj_smul L (differentiableAt_pi.mp hd i) (hw i)
  have hc : barCoeffs (fiberDivergence L Z) z i =
      fiberDivergence L (W i) z + (leviMatrix (fderiv ℝ (fderiv ℝ L) z) *ᵥ Z z) i :=
    wirtingerBar_fiberDivergence hL hZ i
  rw [hs, hc, mul_add, add_sub_cancel_right]
  rfl

end LeanGeometry.Kahler
