module

public import LeanGeometry.GMT.QValued.DLSPairEllipse

/-! # Energy density of the competing two-valued square root -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff ComplexConjugate
attribute [local instance] matchingMetric

variable {n k : ℕ}
local notation "X" => Source 2
local notation "Y" => Source n
local notation "𝔹" => ball (0:X) 1
local notation "𝒟" => dlsUnitBall X
local notation "𝔹c" => closedBall (0:X) 1
local notation "μ" => volume.restrict 𝔹
local notation "𝔻" => ball (0:ℂ) 1
local notation "e" => fun j : Fin 2 => EuclideanSpace.single j (1:ℝ)

variable {c : ℂ}

private theorem two_columns (A : ℂ →L[ℝ] Y) (v w : ℂ) (q : ℝ) (hq : 0 ≤ q)
    (hw : ‖w‖ = q * ‖v‖) :
    ‖A (v+w)‖^2 + ‖A (Complex.I*(v-w))‖^2 ≤
      (1+q)^2 * (‖v‖^2 * dlsPlaneDensity A) := by
  rw [map_add,mul_sub,map_sub,← dlsPlaneDensity_mul]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)).trans ?_
  have he := dlsPlaneDensity_mul A w
  rw [hw,mul_pow,mul_assoc,← dlsPlaneDensity_mul] at he
  rcases hq.eq_or_lt with h|h
  · subst q
    have hz : w = 0 := norm_eq_zero.mp (by simpa using hw)
    simp [hz]
  apply le_of_mul_le_mul_left _ h
  linarith only [he,congrArg (fun x => q*x) he,
    sq_nonneg (q*‖A v‖ - ‖A w‖),sq_nonneg (q*‖A (Complex.I*v)‖ - ‖A (Complex.I*w)‖)]

private theorem root_columns (A : ℂ →L[ℝ] Y) (p c w : ℂ) :
    ‖A (p * dlsStretch (c^2) w)‖ ^ 2 +
      ‖A (p * dlsStretch (c^2) (Complex.I*w))‖ ^ 2 ≤
    (1+‖c‖^2)^2 * (‖p*w‖^2 * dlsPlaneDensity A) := by
  have hl := two_columns A (p*w) (p*(c^2*conj w)) (‖c‖^2) (sq_nonneg _) (by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_conj,norm_mul]
    ring)
  rw [dlsStretch_apply,dlsStretch_apply,map_mul (starRingEnd ℂ),Complex.conj_I,mul_add,
    show p*(Complex.I*w+c^2*(-Complex.I*conj w)) =
      Complex.I*(p*w-p*(c^2*conj w)) by ring]
  exact hl

private theorem plane_zero : dlsPlane 1 = EuclideanSpace.single 0 1 := by
  simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero] using
    Complex.orthonormalBasisOneI.repr_self 0

private theorem plane_one : dlsPlane Complex.I = EuclideanSpace.single 1 1 := by
  simpa only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_one,Matrix.cons_val_zero] using
    Complex.orthonormalBasisOneI.repr_self 1

private theorem inv_root_sq (z : ℂ) :
    ‖(2 * dlsRootBranch (0:Fin 2) z)⁻¹‖^2 = (1/4:ℝ) * ‖z‖⁻¹ := by
  have he : ‖dlsRootBranch (0:Fin 2) z‖^2 = ‖z‖ := by rw [← norm_pow,dlsRootBranch_pow]
  rw [norm_inv,norm_mul,inv_pow,mul_pow,he,mul_inv]
  norm_num

@[expose] def dlsEllipseCoefficient (A : ℂ →L[ℝ] Y) (c : ℂ) :=
  (1+‖c‖^2)^2 * dlsPlaneDensity A / (2*(1-‖c‖^2))

theorem dlsEllipse_density_le (A : ℂ →L[ℝ] Y) (k : ℕ) (hc : ‖c‖ < 1) (x : X) :
    (∑ j, dlsRootBound A (dlsEllipse k c) j x ^ 2) ≤
      dlsEllipseCoefficient A c *
        (dlsPowerJac (2*k) (dlsPlane.symm x) *
          ‖(dlsPlane.symm x)^(2*k) - dlsEllipseCenter c‖⁻¹) := by
  let w := ((2*k:ℕ):ℂ) * dlsPlane.symm x ^ (2*k-1)
  let p := (2 * dlsRootBranch (0:Fin 2) (dlsEllipse k c x))⁻¹
  simp only [Fin.sum_univ_two,dlsRootBound,← plane_zero,← plane_one,dlsEllipse_deriv,
    one_mul,mul_assoc]
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← mul_add]
  refine (mul_le_mul_of_nonneg_left (root_columns A p c w) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [norm_mul,mul_pow,show ‖p‖^2 = _ from inv_root_sq (dlsEllipse k c x)]
  have hh : 0 ≤ dlsPlaneDensity A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (dlsEllipse_reciprocal hc k x)
    (show 0 ≤ (1+‖c‖^2)^2 * ‖w‖^2 * dlsPlaneDensity A / 2 by positivity)
  rw [dlsEllipseCoefficient,show dlsPowerJac (2*k) (dlsPlane.symm x) = ‖w‖^2 from rfl,
    div_eq_mul_inv _ (2*(1-‖c‖^2)),mul_inv]
  linarith only [ht]

end LeanGeometry.QValued
