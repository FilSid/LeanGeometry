module

public import LeanGeometry.Geometry.Kahler.MetricLogDerivative
import Mathlib.Tactic.Ring

/-! # Consecutive traces in the Ricci endomorphism equation

Differentiate a locally constant power trace in a single direction. Cyclicity
gathers all terms of the noncommutative product rule and kills the commutator
in the evolution of the endomorphism. No flow is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

private theorem differentiableAt_matrix_pow {P : V → M} {z : V}
    (hd : DifferentiableAt ℝ P z) (k : ℕ) :
    DifferentiableAt ℝ (fun y ↦ P y ^ k) z := by
  induction k with
  | zero => simpa only [pow_zero] using (differentiableAt_const (1 : M) (x := z) (𝕜 := ℝ))
  | succ k ih => simpa only [pow_succ] using differentiableAt_matrix_mul ih hd

private theorem trace_pow_derivative {P : V → M} {z : V}
    (hd : DifferentiableAt ℝ P z) (v : V) (j k : ℕ) :
    (P z ^ j * fderiv ℝ (fun y ↦ P y ^ (k + 1)) z v).trace =
      ((k + 1 : ℕ) : ℂ) * (P z ^ (j + k) * fderiv ℝ P z v).trace := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have he : (fun y ↦ P y ^ (k + 1 + 1)) = fun y ↦ P y * P y ^ (k + 1) :=
      funext fun _ ↦ pow_succ' _ _
    rw [he, fderiv_matrix_mul_apply hd (differentiableAt_matrix_pow hd (k + 1)),
      Matrix.mul_add, trace_add, ← Matrix.mul_assoc, trace_mul_cycle, ← pow_add,
      ← Matrix.mul_assoc, ← pow_succ, ih, Nat.add_comm (k + 1) j,
      Nat.add_right_comm j 1 k, ← Nat.add_assoc]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private theorem trace_derivative_eq_zero {Q : V → M} {z : V}
    (hd : DifferentiableAt ℝ Q z) {c : ℂ} (hc : ∀ᶠ y in 𝓝 z, (Q y).trace = c) (v : V) :
    (fderiv ℝ Q z v).trace = 0 := by
  have he : (fun y ↦ ∑ i, Q y i i) =ᶠ[𝓝 z] Function.const V c := hc
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_sum, _root_.sum_apply, fderiv_const, Pi.zero_apply, _root_.zero_apply] at h
  · simpa only [fderiv_matrix_entry_apply hd, Matrix.trace, diag_apply] using h
  exact fun i _ ↦ differentiableAt_matrix_entry hd i i

private theorem commutator_trace (A J : M) (k : ℕ) :
    (A ^ k * (J * A - A * J)).trace = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_cycle, ← pow_succ',
    ← Matrix.mul_assoc, ← pow_succ, sub_self]

/-- A locally constant k-th trace gives the next trace in the Ricci
endomorphism equation. The direction v may vanish at z. -/
theorem trace_succ_of_constant_trace_power {P : V → M} {z v : V} {J : M} {a : ℝ}
    (hd : DifferentiableAt ℝ P z)
    (he : fderiv ℝ P z v = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z))
    {k : ℕ} (hk : 0 < k) {c : ℂ} (hc : ∀ᶠ y in 𝓝 z, (P y ^ k).trace = c) :
    (P z ^ (k + 1)).trace = (a : ℂ) * (P z ^ k).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := trace_pow_derivative hd v 0 m
  rw [pow_zero, one_mul, zero_add,
    trace_derivative_eq_zero (differentiableAt_matrix_pow hd (m + 1)) hc v] at h
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h0 := (mul_eq_zero.mp h.symm).resolve_left hm
  rw [he, Matrix.mul_add, trace_add, commutator_trace, zero_add, Matrix.mul_smul,
    trace_smul, Matrix.mul_sub, Matrix.mul_smul, ← pow_add, ← pow_succ, trace_sub,
    trace_smul, Complex.real_smul, Complex.real_smul] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))

end LeanGeometry.Kahler
