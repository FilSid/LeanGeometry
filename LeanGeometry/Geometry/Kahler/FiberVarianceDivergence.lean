module

public import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
public import LeanGeometry.Geometry.Kahler.MetricGradient
import LeanGeometry.Geometry.Kahler.TraceDivergence
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # The weighted complex divergence in a fiber chart

With log density L the divergence is the holomorphic trace of the
vector field derivative plus ∂L evaluated on the field. Twice its real
part is the weighted real divergence. Conjugate multipliers produce
the Hermitian pairing with the antiholomorphic differential.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ComplexConjugate

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)

/-- Holomorphic divergence with respect to the density exp L. -/
@[expose] noncomputable def fiberDivergence (L : V → ℝ) (Z : V → V) (z : V) : ℂ :=
  (∑ i, wirtinger Z z (Pi.single i 1) i) + holomorphicPart (fderiv ℝ L z) (Z z)

/-- Real divergence uses the real coordinate trace and the logarithmic
derivative of the same density. -/
theorem two_mul_fiberDivergence_re (L : V → ℝ) (Z : V → V) (z : V) :
    2 * (fiberDivergence L Z z).re =
      LinearMap.trace ℝ V (fderiv ℝ Z z).toLinearMap + fderiv ℝ L z (Z z) := by
  rw [fiberDivergence, Complex.add_re, mul_add, realTrace_coordinates, Complex.re_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [wirtinger, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div,
      Complex.div_ofNat_re, Complex.sub_re, I_mul_re]
    ring
  change 2 * (fderiv ℝ L z (Z z) / 2) = _
  ring

theorem fiberDivergence_add (L : V → ℝ) {Z W : V → V} {z : V}
    (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W z) :
    fiberDivergence L (Z + W) z = fiberDivergence L Z z + fiberDivergence L W z := by
  rw [fiberDivergence, fiberDivergence, fiberDivergence, Pi.add_apply, map_add, add_add_add_comm,
    ← Finset.sum_add_distrib]
  apply congrArg (· + _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [wirtinger, fderiv_add hZ hW, _root_.add_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem fiberDivergence_smul (L : V → ℝ) {Z : V → V} {z : V}
    (hZ : DifferentiableAt ℝ Z z) (c : ℂ) :
    fiberDivergence L (c • Z) z = c * fiberDivergence L Z z := by
  rw [fiberDivergence, fiberDivergence, Pi.smul_apply, map_smul, smul_eq_mul, mul_add,
    Finset.mul_sum]
  apply congrArg (· + _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [wirtinger, fderiv_const_smul hZ, _root_.smul_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

/-- The product rule with a conjugate complex scalar produces the
sesquilinear pairing needed in integration by parts. -/
theorem fiberDivergence_conj_smul (L : V → ℝ) {u : V → ℂ} {Z : V → V} {z : V}
    (hu : DifferentiableAt ℝ u z) (hZ : DifferentiableAt ℝ Z z) :
    fiberDivergence L (fun y ↦ conj (u y) • Z y) z =
      conj (u z) * fiberDivergence L Z z + star (barCoeffs u z) ⬝ᵥ Z z := by
  have hc := conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hu.hasFDerivAt
  have he (v : V) (i : Fin n) :
      wirtinger (fun y ↦ conj (u y) • Z y) z v i =
        conj (u z) * wirtinger Z z v i + conj (wirtingerBar u z v) * Z z i := by
    have hd (v : V) : fderiv ℝ (fun y ↦ conj (u y) • Z y) z v =
        conj (u z) • fderiv ℝ Z z v + conj (fderiv ℝ u z v) • Z z := by
      exact congrArg (fun A : V →L[ℝ] V ↦ A v) (hc.smul hZ.hasFDerivAt).fderiv
    rw [wirtinger, hd, hd]
    simp only [wirtinger, wirtingerBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
    ring
  rw [fiberDivergence, fiberDivergence, map_smul, smul_eq_mul]
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, barCoeffs, dotProduct, Pi.star_apply,
    Complex.star_def]
  ring

/-- Changing the integration density by a smooth exponential can be
handled by multiplying the real vector field by the density ratio. -/
theorem scaled_fiberDivergence_real {L H : V → ℝ} {Z : V → V} {z : V}
    (hL : DifferentiableAt ℝ L z) (hH : DifferentiableAt ℝ H z)
    (hZ : DifferentiableAt ℝ Z z) :
    let D (y : V) := Real.exp (L y - H y)
    LinearMap.trace ℝ V (fderiv ℝ (D • Z) z).toLinearMap + fderiv ℝ H z (D z • Z z) =
      D z * (2 * (fiberDivergence L Z z).re) := by
  intro D
  have hd : HasFDerivAt D (D z • (fderiv ℝ L z - fderiv ℝ H z)) z :=
    (hL.hasFDerivAt.sub hH.hasFDerivAt).exp
  have h : (fderiv ℝ (D • Z) z).toLinearMap =
      D z • (fderiv ℝ Z z).toLinearMap + (fderiv ℝ D z).toLinearMap.smulRight (Z z) := by
    rw [fderiv_smul hd.differentiableAt hZ]
    rfl
  rw [h, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    two_mul_fiberDivergence_re, hd.fderiv, map_smul, smul_eq_mul]
  change _ + D z * (fderiv ℝ L z (Z z) - fderiv ℝ H z (Z z)) + _ = _
  ring

end LeanGeometry.Kahler
