module

public import LeanGeometry.Bridges.Kahler.WeakLevi
public import LeanGeometry.Geometry.Complex.RealModel
public import Mathlib.MeasureTheory.Measure.WithDensity
import LeanGeometry.Bridges.Kahler.PrimitiveRestriction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Normalized fiber density in affine coordinates

The weak Levi matrix of half the squared Euclidean norm is half the
identity almost everywhere. The factor `2 ^ d` in the density then
cancels its determinant. A continuous nonnegative density agreeing
with this measure is the constant fiber volume on the entire open set.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory TopologicalSpace Set KAWA Matrix Complex
open scoped Distributions ContDiff RealInnerProductSpace

variable {d : ℕ}
local notation "W" => (Fin d → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ

private theorem contDiff_mul_sum_norm_sq (c : ℝ) :
    ContDiff ℝ 2 (fun z : W ↦ c * ∑ j, ‖z j‖ ^ 2) := by
  refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_apply ℝ _ j).norm_sq ℂ

private theorem leviMatrix_mul_sum_norm_sq (c : ℝ) (z : W) :
    leviMatrix (fderiv ℝ (fderiv ℝ (fun u : W ↦ c * ∑ j, ‖u j‖ ^ 2)) z) =
      c • (1 : Mat) := by
  let T := (euclideanModelEquiv d).toContinuousLinearMap
  let H : W →L[ℝ] W →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ W E ℝ).flip T).comp
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp T)
  have hfun : (fun u : W ↦ c * ∑ j, ‖u j‖ ^ 2) = fun u ↦ c * ‖T u‖ ^ 2 := by
    funext u
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hfirst : fderiv ℝ (fun u : W ↦ c * ‖T u‖ ^ 2) = ⇑((c * 2) • H) := by
    funext u
    have h := (T.hasFDerivAt (x := u)).norm_sq.const_mul c
    rw [h.fderiv]
    ext w
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, H, innerSL_apply_apply, smul_eq_mul, two_nsmul,
      _root_.add_apply]
    ring
  rw [hfun, hfirst, ((c * 2) • H).hasFDerivAt.fderiv]
  have hreal (x y : E) : ⟪x, y⟫ = (inner ℂ x y).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hH (u v : W) : ((c * 2) • H) u v = (c * 2) * (star u ⬝ᵥ v).re := by
    change (c * 2) * ⟪T u, T v⟫ = _
    rw [hreal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hI (u : W) : star (I • u) = (-I) • star u := by
    rw [star_smul, Complex.star_def, Complex.conj_I]
  have hLevi (u v : W) : leviValue ((c * 2) • H) u v = c • (star u ⬝ᵥ v) := by
    apply Complex.ext
    · simp only [leviValue, hH, hI, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, neg_re, neg_im,
        Complex.smul_re]
      ring
    · simp only [leviValue, hH, hI, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, neg_re, neg_im,
        Complex.smul_im]
      ring
  ext i j
  change leviValue ((c * 2) • H) (Pi.single i 1) (Pi.single j 1) = c • (1 : Mat) i j
  rw [hLevi, Pi.star_single, star_one, single_dotProduct, one_mul, Matrix.one_apply]
  simp only [Pi.single_apply]

/-- On any open subset of the affine complex model, the classical Levi
matrix of a multiple of the squared norm identifies its weak coefficients. -/
theorem ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq {B : Opens E} {β : E → Mat} (c : ℝ)
    (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : W, let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ y, weakLevi η (q v) y * (c * ∑ j, ‖(euclideanModelEquiv d).symm y j‖ ^ 2)) =
          ∫ y, η y * L y) :
    β =ᵐ[volume.restrict B] fun _ ↦ c • (1 : Mat) := by
  have h := ae_eq_leviMatrix_of_test (g := fun z : W ↦ c * ∑ j, ‖z j‖ ^ 2)
    hβ (fun _ _ ↦ (contDiff_mul_sum_norm_sq c).contDiffAt) hw
  filter_upwards [h] with y hy
  exact hy.trans (leviMatrix_mul_sum_norm_sq c ((euclideanModelEquiv d).symm y))

/-- In the real Euclidean coordinate volume convention, a Hermitian matrix
equal almost everywhere to half the identity has normalized determinant one. -/
theorem ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {β : Y → Mat}
    (hβ : β =ᵐ[μ] fun _ ↦ (1 / 2 : ℝ) • (1 : Mat)) :
    ∀ᵐ y ∂μ, (2 : ℝ) ^ d * (β y).det.re = 1 := by
  filter_upwards [hβ] with y hy
  rw [hy, det_smul_of_tower, det_one, Fintype.card_fin]
  have hpow : (((1 / 2 : ℝ) ^ d : ℝ) • (1 : ℂ)).re = (1 / 2 : ℝ) ^ d := by
    rw [Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one]
  rw [hpow, ← mul_pow]
  norm_num

/-- If the fiber-volume measure for the weak Levi matrix of half the
squared norm has a continuous nonnegative density on an open set, that
density is pointwise the fiber volume. -/
theorem eqOn_radial_fiber_density {B : Opens E} {β : E → Mat} {m : E → ℝ} {V_F : ℝ}
    (hβ : ∀ y ∈ B, (β y).IsHermitian)
    (hw : ∀ v : W, let L := fun y ↦ 2 * (star v ⬝ᵥ (β y *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ y, weakLevi η (q v) y * ((1 / 2 : ℝ) * ∑ j, ‖(euclideanModelEquiv d).symm y j‖ ^ 2)) =
          ∫ y, η y * L y)
    (hm : ContinuousOn m B) (hm₀ : ∀ y ∈ B, 0 ≤ m y) (hV : 0 ≤ V_F)
    (hμ : (volume.restrict (B : Set E)).withDensity
        (fun y ↦ ENNReal.ofReal (2 ^ d * V_F * (β y).det.re)) =
      (volume.restrict (B : Set E)).withDensity (fun y ↦ ENNReal.ofReal (m y))) :
    Set.EqOn m (fun _ ↦ V_F) B := by
  let ρ := volume.restrict (B : Set E)
  have hdet := ae_two_pow_mul_det_re_eq_one_of_ae_eq_half_smul_one
    (ae_eq_smul_one_of_weakLevi_mul_sum_norm_sq (1 / 2) hβ hw)
  have hc : ρ.withDensity (fun y ↦ ENNReal.ofReal (2 ^ d * V_F * (β y).det.re)) =
      ρ.withDensity (fun _ ↦ ENNReal.ofReal V_F) := by
    apply withDensity_congr_ae
    filter_upwards [hdet] with y hy
    rw [mul_right_comm, hy, one_mul]
  have hmeas := (hm.aemeasurable (μ := volume) B.isOpen.measurableSet).ennreal_ofReal
  have hae := (withDensity_eq_iff_of_sigmaFinite hmeas aemeasurable_const).mp (hμ.symm.trans hc)
  have he : m =ᵐ[ρ] fun _ ↦ V_F := by
    filter_upwards [hae, ae_restrict_mem B.isOpen.measurableSet] with y hy hyB
    exact (ENNReal.ofReal_eq_ofReal_iff (hm₀ y hyB) hV).mp hy
  exact Measure.eqOn_open_of_ae_eq he B.isOpen hm continuousOn_const

end LeanGeometry.Kahler
