module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # The first-variation calculation in Huisken (1990), p. 289

An adapted orthonormal frame has unit normal in slot zero. The other `n` slots
are tangent. Frames are only used pointwise and need not vary continuously.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace LeanGeometry.Huisken1990

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Tangential divergence in an orthonormal frame at `x`. -/
@[expose] public noncomputable def tangentialDivergence (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (Y : E → E) (x : E) : ℝ :=
  ∑ i : Fin n, ⟪b i.succ, fderiv ℝ Y x (b i.succ)⟫_ℝ

/-- Closed-surface first variation with scalar mean curvature `H`, so the
mean curvature vector is `-H • ν`. The reference measure is multiplied by `J`.
This is an integration-by-parts hypothesis for arbitrary ambient test fields. -/
@[expose] public def HasClosedFirstVariation {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (F : P → E) (J H : P → ℝ) (frame : P → OrthonormalBasis (Fin (n + 1)) ℝ E) : Prop :=
  ∀ Y : E → E, ContDiff ℝ 1 Y →
    ∫ p, J p * (tangentialDivergence (frame p) Y (F p) -
      H p * ⟪frame p 0, Y (F p)⟫_ℝ) ∂μ = 0

/-- Divergence of a radially weighted position vector. This computes the
`tangential` square in the first-variation step of Theorem 3.1. -/
public theorem tangentialDivergence_weightedPosition
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) {w : E → ℝ} {x : E} {k : ℝ}
    (hw : HasFDerivAt w (k • innerSL ℝ x) x) :
    tangentialDivergence b (fun y => w y • y) x =
      n * w x + k * (‖x‖ ^ 2 - ⟪x, b 0⟫_ℝ ^ 2) := by
  have hY := hw.smul (hasFDerivAt_id x)
  have hsum := b.sum_sq_inner_left x
  rw [Fin.sum_univ_succ] at hsum
  have hterm (i : Fin n) : ⟪b i.succ, fderiv ℝ (fun y => w y • y) x (b i.succ)⟫_ℝ =
      w x + k * ⟪x, b i.succ⟫_ℝ ^ 2 := by
    rw [show fderiv ℝ (fun y => w y • y) x = _ from hY.fderiv]
    simp [inner_add_right, real_inner_smul_right,
      b.orthonormal.norm_eq_one, real_inner_comm (b i.succ) x, pow_two, mul_assoc]
  simp only [tangentialDivergence, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hsum]
  ring

end LeanGeometry.Huisken1990
