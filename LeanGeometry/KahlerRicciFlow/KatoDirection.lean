module

public import LeanGeometry.Analysis.Matrix.TraceSquare
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import all LeanGeometry.KahlerRicciFlow.CalabiDerivative
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Ring

/-!
# A directional Kato inequality for the Calabi contraction

This is the fixed-metric estimate used in the mixed term of
Sherman–Weinkove §2, equation (2.4). Real differentiability suffices.
The proof uses the discriminant, including when the tensor vanishes.
-/

public section
namespace KAWA
open Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)
local notation "Tns" => (Fin n → Mat)

private noncomputable def pairingInFirst (G : Mat) (B : Tns) : Tns →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A ↦ (pair G A B).re
    map_add' := by
      intro A C
      simp only [pair, Pi.add_apply, trace_add, mul_add,
        Finset.sum_add_distrib, Complex.add_re]
    map_smul' := by
      intro r A
      simp only [pair, Pi.smul_apply, trace_smul, mul_smul_comm,
        ← Finset.smul_sum, Complex.smul_re, RingHom.id_apply] }

private theorem pairingInFirst_swap {G : Mat} (hG : G.PosDef) (A B : Tns) :
    pairingInFirst G A B = pairingInFirst G B A := by
  change (pair G B A).re = (pair G A B).re
  rw [pair_swap hG A B, Complex.star_def, Complex.conj_re]

private noncomputable def pairing {G : Mat} (hG : G.PosDef) : Tns →L[ℝ] Tns →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := pairingInFirst G
    map_add' := by
      intro A B
      refine ContinuousLinearMap.ext fun C ↦ ?_
      rw [pairingInFirst_swap hG, map_add, _root_.add_apply,
        pairingInFirst_swap hG C A, pairingInFirst_swap hG C B]
    map_smul' := by
      intro r A
      refine ContinuousLinearMap.ext fun B ↦ ?_
      rw [pairingInFirst_swap hG, map_smul, _root_.smul_apply,
        pairingInFirst_swap hG B A, RingHom.id_apply] }

/-- For the three inverse-metric weights held fixed, the real directional
derivative of the squared tensor norm has the sharp factor four after squaring. -/
theorem sq_deriv_traceTensorSquare_le {G : Mat} (hG : G.PosDef)
    {B : V → Tns} {z : V} (hB : DifferentiableAt ℝ B z) (v : V) :
    (fderiv ℝ (fun y ↦ (traceTensorSquare G G (B y)).re) z v) ^ 2 ≤
      4 * (traceTensorSquare G G (B z)).re * (traceTensorSquare G G (fderiv ℝ B z v)).re := by
  let F := pairing hG
  let A := B z
  let D := fderiv ℝ B z v
  have h (t : ℝ) :
      0 ≤ F A A * (t * t) + (F A D + F D A) * t + F D D := by
    have hn : 0 ≤ F (t • A + D) (t • A + D) :=
      (Complex.nonneg_iff.mp (traceTensorSquare_nonneg hG hG (t • A + D))).1
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hn
    convert hn using 1
    ring
  have hd := discrim_le_zero h
  rw [discrim, sub_nonpos] at hd
  change (fderiv ℝ (fun y ↦ F (B y) (B y)) z v) ^ 2 ≤ 4 * F A A * F D D
  erw [F.fderiv_of_bilinear hB hB]
  exact hd

end KAWA
