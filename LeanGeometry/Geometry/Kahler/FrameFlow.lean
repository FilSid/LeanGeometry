module

public import LeanGeometry.Geometry.Kahler.FlowVariation
public import LeanGeometry.Analysis.Matrix.JacobiDet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

/-! # Differentiating an anticanonical weight identity

The derivative of the complex Jacobian determinant of a holomorphic
flow at the identity is the complex trace of the velocity derivative.
The anticanonical power contributes the multiplicative factor m.
-/

public section
namespace LeanGeometry.Kahler
open KAWA Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem initial_jacobian (F : ℝ → V → V) (A : V → V) {z : V}
    (h0 : F 0 =ᶠ[𝓝 z] id)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (0,z))
    (hh : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (F t) z)
    (ha : DifferentiableAt ℂ A z)
    (h : ∀ᶠ y in 𝓝 z, HasDerivAt (fun t ↦ F t y) (A y) 0) :
    let J := fun t ↦ LinearMap.toMatrix' (fderiv ℂ (F t) z).toLinearMap
    J 0 = 1 ∧ HasDerivAt (fun t ↦ (J t).det)
      (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace 0 := by
  intro J
  let B := LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap
  have hJ : J 0 = 1 := by
    simp only [J, h0.fderiv_eq, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  have hvar := hasDerivAt_flow_fderiv F A hF (by
    rw [h0.self_of_nhds]; exact ha.restrictScalars ℝ) (by
      filter_upwards [h,h0] with y hy hy'
      rw [hy']; exact hy)
  have hd (v : V) : HasDerivAt (fun t ↦ fderiv ℂ (F t) z v) (fderiv ℂ A z v) 0 := by
    have hv := hvar v
    rw [h0.self_of_nhds, id_eq, h0.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply,
      ha.fderiv_restrictScalars ℝ] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards [hh] with t ht
    rw [ht.fderiv_restrictScalars ℝ]
    rfl
  have hJ' : HasDerivAt J B 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    exact fun j ↦ hasDerivAt_pi.mp (hd (Pi.single j 1)) i
  refine ⟨hJ, ?_⟩
  have hdet := hasDerivWithinAt_det (hJ'.hasDerivWithinAt (s := Set.univ))
    (by rw [hJ, det_one]; exact isUnit_one)
  rw [hasDerivWithinAt_univ, hJ, det_one, inv_one, Matrix.one_mul, one_mul] at hdet
  exact hdet

/-- The infinitesimal equation follows from the action of one flow on a
single local anticanonical coefficient. Only the germ at time zero enters. -/
theorem anticanonical_derivative (m : ℕ) (r : ℝ) (s : V → ℂ) (F : ℝ → V → V)
    (A : V → V) {z : V} (hs : DifferentiableAt ℂ s z) (h0 : F 0 =ᶠ[𝓝 z] id)
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (0,z))
    (hh : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℂ (F t) z)
    (ha : DifferentiableAt ℂ A z)
    (h : ∀ᶠ y in 𝓝 z, HasDerivAt (fun t ↦ F t y) (A y) 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), s (F t z) = (Real.exp (r * t) : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ (F t) z).toLinearMap).det ^ m * s z) :
    fderiv ℂ s z (A z) - (m : ℂ) *
      (LinearMap.toMatrix' (fderiv ℂ A z).toLinearMap).trace * s z = (r : ℂ) * s z := by
  obtain ⟨hJ,hdet⟩ := initial_jacobian F A h0 hF hh ha h
  have ht := ((((hasDerivAt_id' (0 : ℝ)).const_mul r).exp.ofReal_comp.mul
    (hdet.pow m)).mul_const (s z)).congr_of_eventuallyEq he
  have hs' : HasFDerivAt s ((fderiv ℂ s z).restrictScalars ℝ) (F 0 z) := by
    rw [h0.self_of_nhds]
    exact hs.hasFDerivAt.restrictScalars ℝ
  have hd := (hs'.comp_hasDerivAt 0 h.self_of_nhds).unique ht
  simp only [ContinuousLinearMap.coe_restrictScalars', mul_zero, Real.exp_zero,
    Complex.ofReal_one, Pi.pow_apply, mul_one, one_mul, hJ, det_one, one_pow] at hd
  rw [hd]
  ring

end LeanGeometry.Kahler
