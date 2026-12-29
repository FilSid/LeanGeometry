module

public import LeanGeometry.Geometry.Kahler.DiracBochnerOperators
public import LeanGeometry.LinearAlgebra.DiracExteriorDerivative
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Wirtinger product rules for the exterior representation

The weighted derivative of a matrix acting on a vector has one ordinary
matrix derivative and one weighted vector derivative. The derivative of
the exterior representation records the induced connection.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex LeanGeometry.Exterior
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "W" => (Finset (Fin n) → ℂ)
variable {z : Fin n → ℂ} {u : (Fin n → ℂ) → (Finset (Fin n) → ℂ)} {L : (Fin n → ℂ) → ℝ}

private noncomputable def spinAction : Spin n →L[ℂ] W →L[ℂ] W :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    Matrix.toLin'.toLinearMap)

private theorem spin_action_deriv {A : V → Spin n}
    (hA : DifferentiableAt ℝ A z) (hu : DifferentiableAt ℝ u z) (v : V) :
    fderiv ℝ (fun y ↦ A y *ᵥ u y) z v = A z *ᵥ fderiv ℝ u z v +
      fderiv ℝ A z v *ᵥ u z := by
  let B := (spinAction (n := n)).bilinearRestrictScalars ℝ
  have h := (B.hasFDerivAt.comp z hA.hasFDerivAt).clm_apply hu.hasFDerivAt
  exact congrArg (fun d : V →L[ℝ] W ↦ d v) h.fderiv

/-- Product rule for the weighted holomorphic derivative on column vectors. -/
theorem weightedPartial_mulVec (L : V → ℝ) (i : Fin n) {A : V → Spin n}
    (hA : DifferentiableAt ℝ A z) (hu : DifferentiableAt ℝ u z) :
    weightedPartial L i (fun y ↦ A y *ᵥ u y) z =
      wirtinger A z (Pi.single i 1) *ᵥ u z + A z *ᵥ weightedPartial L i u z := by
  have h (v : V) : wirtinger (fun y ↦ A y *ᵥ u y) z v =
      A z *ᵥ wirtinger u z v + wirtinger A z v *ᵥ u z := by
    unfold wirtinger
    rw [spin_action_deriv hA hu, spin_action_deriv hA hu]
    simp only [smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, smul_add, smul_sub,
      add_sub_add_comm]
    rfl
  unfold weightedPartial
  rw [h, mulVec_add, mulVec_smul, add_comm (_ *ᵥ _), add_assoc]

private theorem lift_log_deriv (A B C : M n) :
    (2 : ℂ)⁻¹ • (lift A * infinitesimal (A⁻¹ * B) - I • (lift A * infinitesimal (A⁻¹ * C))) =
      lift A * infinitesimal (A⁻¹ * ((2 : ℂ)⁻¹ • (B - I • C))) := by
  simp only [Matrix.mul_smul, Matrix.mul_sub, map_smul infinitesimal, map_sub infinitesimal]

/-- Holomorphic logarithmic derivative of the exterior action. -/
theorem wirtinger_lift_of_isUnit {A : V → M n} (hA : DifferentiableAt ℝ A z)
    (hi : IsUnit (A z)) (x : V) :
    wirtinger (fun y ↦ lift (A y)) z x =
      lift (A z) * infinitesimal ((A z)⁻¹ * wirtinger A z x) := by
  have h (v : V) : fderiv ℝ (fun y ↦ lift (A y)) z v =
      lift (A z) * infinitesimal ((A z)⁻¹ * fderiv ℝ A z v) := by
    change fderiv ℝ (lift ∘ A) z v = _
    erw [fderiv_comp z ((contDiff_lift n).differentiable (by simp) _) hA,
      ContinuousLinearMap.comp_apply, fderiv_lift_of_isUnit hi]
    rfl
  unfold wirtinger
  erw [h x, h (I • x)]
  exact lift_log_deriv (A z) (fderiv ℝ A z x) (fderiv ℝ A z (I • x))

end LeanGeometry.Kahler
