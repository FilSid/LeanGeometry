module

public import LeanGeometry.Bridges.Kahler.PoincareLelongLinear
public import LeanGeometry.Geometry.Complex.ReflectionCoordinates
import Mathlib.Tactic.Ring

/-! # Poincaré–Lelong in reflection coordinates

The first component of the reflection chart is a defining equation for the
reflecting hyperplane. Completing it with any linear coordinates on that
hyperplane gives a change of ambient coordinates with a real Jacobian.
The resulting pairing is independent of the choice of completion.
-/

public section
namespace LeanGeometry.ReflectionCoordinates

open MeasureTheory KAWA Complex LeanGeometry.Kahler
open scoped ContDiff

variable {m : ℕ} {H : Type*} [Group H]
    {ρ : ContRepresentation ℂ H (Fin (m + 1) → ℂ)} {D : Submodule ℂ (Fin (m + 1) → ℂ)}
    (B : ReflectionCoordinates ρ D) {φ : (Fin (m + 1) → ℂ) → ℝ}
local notation "V" => (Fin (m + 1) → ℂ)
local notation "T" => (Fin m → ℂ)

/-- Choose tangential coordinates by cancelling the common normal factor
in the two product descriptions of the ambient space. -/
@[expose] noncomputable def tangentEquiv : D ≃L[ℂ] T :=
  ContinuousLinearEquiv.ofFinrankEq (by
    let L : (ℂ × T) ≃L[ℂ] V := Fin.consEquivL ℂ (fun _ : Fin (m + 1) ↦ ℂ)
    have h := (B.e.symm.trans L.symm).toLinearEquiv.finrank_eq
    rwa [Module.finrank_prod, Module.finrank_prod, add_right_inj] at h)

/-- The ambient linear change of coordinates with the chosen normal
coordinate and prescribed coordinates on the hyperplane. -/
@[expose] noncomputable def normalCoordEquiv (a : D ≃L[ℂ] T) : V ≃L[ℂ] V :=
  (B.e.trans ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr a)).trans
    (Fin.consEquivL ℂ (fun _ : Fin (m + 1) ↦ ℂ))

theorem normalCoordEquiv_apply (a : D ≃L[ℂ] T) (z : V) :
    B.normalCoordEquiv a z = Fin.cons (B.e z).1 (a (B.e z).2) :=
  rfl

@[simp] theorem normalCoordEquiv_zero (a : D ≃L[ℂ] T) (z : V) :
    B.normalCoordEquiv a z 0 = (B.e z).1 := by
  rw [B.normalCoordEquiv_apply, Fin.cons_zero]

@[simp] theorem normalCoordEquiv_symm_cons_zero (a : D ≃L[ℂ] T) (y : T) :
    (B.normalCoordEquiv a).symm (Fin.cons (0 : ℂ) y) = (a.symm y : V) := by
  apply (B.normalCoordEquiv a).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, B.normalCoordEquiv_apply, B.map_subtype]
  simp

/-- The hyperplane integration current on scalar tests, evaluated on the
directions u and v. The normalization excludes the Poincaré–Lelong factor 2π. -/
@[expose] noncomputable def hyperplaneIntegral (φ : V → ℝ) (u v : V) : ℝ :=
  |(LinearMap.det ((B.normalCoordEquiv B.tangentEquiv).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| *
    ((star (B.e u).1 * (B.e v).1).im * ∫ y : T, φ (B.tangentEquiv.symm y : V))

/-- The potential is locally integrable even at points of the branch. -/
theorem locallyIntegrable_log_normSq_fst :
    LocallyIntegrable (fun z : V ↦ Real.log (normSq (B.e z).1)) := by
  simpa only [normalCoordEquiv_zero] using
    locallyIntegrable_log_normSq_linearCoord (B.normalCoordEquiv B.tangentEquiv)

theorem integrable_log_normSq_fst_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    Integrable (fun z : V ↦ Real.log (normSq (B.e z).1) * localDDC φ z ![u,v]) :=
  integrable_mul_localDDC B.locallyIntegrable_log_normSq_fst hφ hc u v

include B in
/-- The parametrization by any tangential coordinates gives an integrable slice. -/
theorem integrable_hyperplane_slice (a : D ≃L[ℂ] T) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun y : T ↦ φ (a.symm y : V)) := by
  simpa only [normalCoordEquiv_symm_cons_zero] using
    integrable_linearCoord_slice (B.normalCoordEquiv a) hφ hc 0

private theorem integral_log_normSq_fst_eq (a : D ≃L[ℂ] T) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (u v : V) :
    (∫ z : V, Real.log (normSq (B.e z).1) * localDDC φ z ![u,v]) =
      2 * Real.pi * (|(LinearMap.det ((B.normalCoordEquiv a).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| *
        ((star (B.e u).1 * (B.e v).1).im * ∫ y : T, φ (a.symm y : V))) := by
  have h := integral_log_normSq_linearCoord_mul_localDDC (B.normalCoordEquiv a) hφ hc u v
  simp only [normalCoordEquiv_zero, normalCoordEquiv_symm_cons_zero] at h
  rw [h]
  ring

/-- The logarithmic singularity contributes 2π times hyperplane integration. -/
theorem integral_log_normSq_fst_mul_localDDC
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u v : V) :
    (∫ z : V, Real.log (normSq (B.e z).1) * localDDC φ z ![u,v]) =
      2 * Real.pi * B.hyperplaneIntegral φ u v :=
  B.integral_log_normSq_fst_eq B.tangentEquiv hφ hc u v

/-- The weighted slice integral is unchanged by any tangential coordinate change. -/
theorem hyperplaneIntegral_eq (a : D ≃L[ℂ] T) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (u v : V) :
    B.hyperplaneIntegral φ u v =
      |(LinearMap.det ((B.normalCoordEquiv a).restrictScalars ℝ : V →ₗ[ℝ] V))⁻¹| *
        ((star (B.e u).1 * (B.e v).1).im * ∫ y : T, φ (a.symm y : V)) := by
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  rw [← B.integral_log_normSq_fst_mul_localDDC hφ hc, B.integral_log_normSq_fst_eq a hφ hc]

end LeanGeometry.ReflectionCoordinates
