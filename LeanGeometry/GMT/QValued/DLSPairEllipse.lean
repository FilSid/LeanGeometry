module

public import LeanGeometry.GMT.QValued.DLSPairRoot

/-! # A pair of branches with the prescribed elliptical boundary values

The square of zᵏ + c conjugate(zᵏ) on the unit circle extends as an affine
function of z²ᵏ and its conjugate. After taking the two square roots, undo
the boundary stretch by a real-linear map.
-/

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

variable {c z : ℂ} {A : ℂ →L[ℝ] Source n}

@[expose] def dlsStretch (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + c • Complex.conjCLE.toContinuousLinearMap

theorem dlsStretch_apply (c z : ℂ) : dlsStretch c z = z + c * conj z := rfl

@[expose] def dlsUnstretch (A : ℂ →L[ℝ] Y) (c : ℂ) :=
  (1-‖c‖^2)⁻¹ • A.comp (dlsStretch (-c))

theorem dlsUnstretch_cancel (hc : ‖c‖ < 1) (A : ℂ →L[ℝ] Y) (z : ℂ) :
    dlsUnstretch A c (dlsStretch c z) = A z := by
  have h : dlsStretch (-c) (dlsStretch c z) = (1-‖c‖^2) • z := by
    simp only [dlsStretch_apply,map_add,map_mul,starRingEnd_self_apply,Complex.real_smul,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.mul_conj']
    ring
  have hp : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  rw [dlsUnstretch,smul_apply,ContinuousLinearMap.comp_apply,h,map_smul,
    inv_smul_smul₀ hp.ne']

@[expose] def dlsEllipseCenter (c : ℂ) : ℂ := -(2*c) / (1+(‖c‖:ℂ)^2)

theorem dls_ellipse_center (c : ℂ) :
    dlsStretch (c^2) (dlsEllipseCenter c) = -(2*c) := by
  have hp : 1 + (‖c‖:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1 + ‖c‖^2 ≠ 0 by positivity)
  simp only [dlsStretch_apply,dlsEllipseCenter,map_div₀,map_neg,map_mul,map_ofNat,map_add,
    map_one,map_pow,Complex.conj_ofReal]
  field_simp
  rw [← Complex.mul_conj']
  ring

@[expose] def dlsEllipse (k : ℕ) (c : ℂ) (x : X) : ℂ :=
  dlsStretch (c^2) ((dlsPlane.symm x)^(2*k)) + 2*c

theorem dlsEllipse_smooth (k : ℕ) (c : ℂ) : ContDiff ℝ 1 (dlsEllipse k c) := by
  unfold dlsEllipse
  fun_prop

theorem dlsEllipse_eq (k : ℕ) (c : ℂ) (x : X) :
    dlsEllipse k c x =
      dlsStretch (c^2) ((dlsPlane.symm x)^(2*k) - dlsEllipseCenter c) := by
  rw [map_sub,dls_ellipse_center,sub_neg_eq_add]
  rfl

theorem dlsEllipse_boundary (k : ℕ) (c : ℂ) (x : X) (hx : ‖x‖ = 1) :
    (dlsStretch c (dlsPlane.symm x ^ k))^2 = dlsEllipse k c x := by
  let w := dlsPlane.symm x ^ k
  have hw : ‖w‖ = 1 := by unfold w; rw [norm_pow,dlsPlane.symm.norm_map,hx,one_pow]
  have he : w * conj w = 1 := by rw [Complex.mul_conj',hw]; norm_num
  rw [dlsEllipse,Nat.mul_comm,pow_mul]
  change dlsStretch c w ^ 2 = dlsStretch (c^2) (w^2) + 2*c
  simp only [dlsStretch_apply,map_pow]
  linear_combination 2*c * he

theorem dlsEllipse_reciprocal (hc : ‖c‖ < 1) (k : ℕ) (x : X) :
    ‖dlsEllipse k c x‖⁻¹ ≤
      (1-‖c‖^2)⁻¹ * ‖(dlsPlane.symm x)^(2*k) - dlsEllipseCenter c‖⁻¹ := by
  rw [dlsEllipse_eq]
  set v := (dlsPlane.symm x)^(2*k) - dlsEllipseCenter c
  by_cases h : v = 0
  · simp [h]
  have hp : 0 < 1-‖c‖^2 := by nlinarith [norm_nonneg c]
  rw [← mul_inv]
  apply inv_anti₀ (mul_pos hp (norm_pos_iff.mpr h))
  have hl := norm_add_le (v+c^2*conj v) (-(c^2*conj v))
  rw [add_neg_cancel_right,norm_neg,norm_mul,norm_pow,Complex.norm_conj] at hl
  rw [dlsStretch_apply]
  linarith

theorem dlsEllipse_deriv (k : ℕ) (c : ℂ) (x : X) (z : ℂ) :
    fderiv ℝ (dlsEllipse k c) x (dlsPlane z) =
      dlsStretch (c^2) (z * ((2*k:ℕ):ℂ) * dlsPlane.symm x ^ (2*k-1)) := by
  let L := dlsPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (dlsPower_hasFDerivAt (2*k) (L x)).comp x L.hasFDerivAt
  have hh := ((dlsStretch (c^2)).hasFDerivAt.comp x hd).add_const (2*c)
  rw [show fderiv ℝ (dlsEllipse k c) x = _ from hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,show L (dlsPlane z) = z from dlsPlane.symm_apply_apply z]
  change dlsStretch _ (z * (((2*k:ℕ):ℂ) * dlsPlane.symm x ^ (2*k-1))) = _
  rw [mul_assoc]

end LeanGeometry.QValued
