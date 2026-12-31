module

public import LeanGeometry.Geometry.Complex.ReflectionPower
public import LeanGeometry.Geometry.Kahler.VolumeRicci

/-! # Testing a pulled-back complex Hessian in adjugate directions

For a power map in one normal coordinate the adjugate fixes the normal
direction and scales all tangential directions by the complex Jacobian.
The formulas extend across the branch since they involve no division.
-/

public section
namespace LeanGeometry.ReflectionCoordinates

open KAWA Matrix
open scoped ContDiff

variable {H : Type*} [Group H]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
local notation "r" => (Nat.card (linearFixingSubgroup ρ D))

/-- The adjugate of the normal power differential applied to a test vector. -/
@[expose] noncomputable def normalAdjugate (z u : E) : E :=
  B.e.symm ((B.e u).1, (fderiv ℂ B.normalPower z).toLinearMap.det • (B.e u).2)

theorem contDiff_normalAdjugate (u : E) :
    ContDiff ℂ ω (fun z ↦ B.normalAdjugate z u) := by
  simp only [normalAdjugate, B.det_fderiv_normalPower]
  exact B.e.symm.contDiff.comp (contDiff_const.prodMk
    ((contDiff_const.mul ((contDiff_fst.comp B.e.contDiff).pow (r - 1))).smul contDiff_const))

/-- The differential sends each adjugate direction to the original
direction multiplied by the Jacobian, including at its zeros. -/
theorem fderiv_normalPower_normalAdjugate (z u : E) :
    fderiv ℂ B.normalPower z (B.normalAdjugate z u) =
      (fderiv ℂ B.normalPower z).toLinearMap.det • u := by
  have hd := B.e.symm.hasFDerivAt.comp z
    (((contDiff_normalPowerMap r).differentiable (by simp) (B.e z)).hasFDerivAt.comp z
      B.e.hasFDerivAt)
  rw [normalAdjugate, B.det_fderiv_normalPower]
  change HasFDerivAt B.normalPower _ z at hd
  rw [hd.fderiv]
  apply B.e.injective
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_normalPowerMap_apply, map_smul]
  rfl

end General

variable {m : ℕ} {ρ : ContRepresentation ℂ H (Fin m → ℂ)} {D : Submodule ℂ (Fin m → ℂ)}
    (B : ReflectionCoordinates ρ D)

local notation "V" => (Fin m → ℂ)

/-- Evaluating the pulled-back Hessian on adjugate directions contributes
exactly the real Jacobian of the normal power, even at critical points. -/
theorem localDDC_comp_normalPower {φ : V → ℝ} {z : V}
    (hφ : ContDiffAt ℝ 2 φ (B.normalPower z)) (u v : V) :
    localDDC (φ ∘ B.normalPower) z ![B.normalAdjugate z u, B.normalAdjugate z v] =
      Complex.normSq (fderiv ℂ B.normalPower z).toLinearMap.det *
        localDDC φ (B.normalPower z) ![u, v] := by
  have hq : ContDiffAt ℂ 2 B.normalPower z := B.contDiff_normalPower.contDiffAt.of_le (by simp)
  unfold localDDC
  rw [extDeriv_dC_comp_complex hφ hq, B.fderiv_normalPower_normalAdjugate,
    B.fderiv_normalPower_normalAdjugate, extDeriv_dC_eq hφ, extDeriv_dC_eq hφ,
    ← dotProduct_leviMatrix, ← dotProduct_leviMatrix, star_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul, mul_left_comm]

end LeanGeometry.ReflectionCoordinates
