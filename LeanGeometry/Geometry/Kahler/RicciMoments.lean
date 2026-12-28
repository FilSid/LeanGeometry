module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-! # Ricci endomorphisms with two consecutive trace recurrences

The difference B A⁻¹ B − a B is Hermitian even though A⁻¹ B need not be.
Its squared norm in the metric A can be read from the second, third and
fourth traces. Vanishing of that norm forces a scaled projection identity
and hence semipositivity.
-/

public section
namespace LeanGeometry.Kahler

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem trace_residual {P : Mat} {c : ℂ}
    (h2 : (P ^ 3).trace = c * (P ^ 2).trace)
    (h3 : (P ^ 4).trace = c * (P ^ 3).trace) :
    ((P ^ 2 - c • P) * (P ^ 2 - c • P)).trace = 0 := by
  have h (k : ℕ) (hk : (P ^ (2 + k)).trace = c * (P ^ (1 + k)).trace) :
      ((P ^ 2 - c • P) * P ^ k).trace = 0 := by
    rw [Matrix.sub_mul, smul_mul_assoc, ← pow_add, ← pow_succ', trace_sub,
      trace_smul, smul_eq_mul, hk, Nat.add_comm k 1, sub_self]
  have h1 : ((P ^ 2 - c • P) * P).trace = 0 := by simpa only [pow_one] using h 1 h2
  rw [Matrix.mul_sub, mul_smul_comm, trace_sub, trace_smul, h 2 h3, h1, smul_zero, sub_self]

private theorem eq_zero_of_metric_trace {A D : Mat} (hA : A.PosDef) (hD : D.IsHermitian)
    (h : ((A⁻¹ * D) * (A⁻¹ * D)).trace = 0) : D = 0 := by
  obtain ⟨R, hR, hr⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hA.inv.isStrictlyPositive
  let Y := Rᴴ * D * R
  have he : (Yᴴ * Y).trace = ((A⁻¹ * D) * (A⁻¹ * D)).trace := by
    rw [hr, Matrix.mul_assoc, ← Matrix.mul_assoc D, ← trace_mul_cycle (star R)
      (D * (R * star R) * D) R]
    simp only [Y, conjTranspose_mul, conjTranspose_conjTranspose, hD.eq,
      star_eq_conjTranspose, Matrix.mul_assoc]
  have hy := trace_conjTranspose_mul_self_eq_zero_iff.mp (he.trans h)
  apply (show IsUnit Rᴴ from hR.star).mul_left_cancel
  apply hR.mul_right_cancel
  simpa only [mul_zero, zero_mul] using hy

/-- The two trace recurrences force the endomorphism to be a positive
multiple of a projection. No sign or rank assumption is made on B. -/
theorem posSemidef_of_trace_moments {A B : Mat} (hA : A.PosDef) (hB : B.IsHermitian)
    {a : ℝ} (ha : 0 < a)
    (h2 : ((A⁻¹ * B) ^ 3).trace = (a : ℂ) * ((A⁻¹ * B) ^ 2).trace)
    (h3 : ((A⁻¹ * B) ^ 4).trace = (a : ℂ) * ((A⁻¹ * B) ^ 3).trace) :
    (A⁻¹ * B) ^ 2 = (a : ℂ) • (A⁻¹ * B) ∧ B.PosSemidef := by
  let D := B * A⁻¹ * B - (a : ℂ) • B
  have hD : D.IsHermitian := by
    change Dᴴ = D
    simp only [D, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, hB.eq,
      hA.inv.isHermitian.eq, Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  have he : A⁻¹ * D = (A⁻¹ * B) ^ 2 - (a : ℂ) • (A⁻¹ * B) := by
    simp only [D, Matrix.mul_sub, mul_smul_comm, sq, Matrix.mul_assoc]
  have hz : D = 0 := eq_zero_of_metric_trace hA hD (by rw [he]; exact trace_residual h2 h3)
  have heq : B * A⁻¹ * B = (a : ℂ) • B := sub_eq_zero.mp hz
  constructor
  · apply sub_eq_zero.mp
    rw [← he, hz, mul_zero]
  · have hp := hA.inv.posSemidef.conjTranspose_mul_mul_same B
    rw [hB.eq, heq] at hp
    have ha' : (0 : ℂ) < a := Complex.zero_lt_real.mpr ha
    simpa only [inv_smul_smul₀ ha'.ne'] using hp.smul (inv_nonneg.mpr ha'.le)

end LeanGeometry.Kahler
