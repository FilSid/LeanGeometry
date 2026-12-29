module

public import LeanGeometry.Analysis.Matrix.TraceSquare
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanGeometry.Geometry.Kahler.MetricLogDerivative
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# First derivatives in a moving frame for the local Calabi estimate

The derivative of the contraction depends only on the tensor variation
at a point where the metric has vanishing first derivative. The product
rule identifies precisely when a frame change achieves this condition.
-/

public section

namespace KAWA

open Matrix
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)
local notation "P" => (M × (Fin n → M))

private theorem differentiableAt_traceTensorSquare_re {G : M} (hp : G.PosDef) (A : Fin n → M) :
    DifferentiableAt ℝ (fun p : P ↦ (traceTensorSquare p.1 p.1 p.2).re) (G,A) := by
  have hinv : DifferentiableAt ℝ (fun p : P ↦ p.1⁻¹) (G,A) :=
    ((inverse_smooth (isUnit_iff_ne_zero.mpr hp.det_pos.ne')).differentiableAt (by simp)).comp
      (f := Prod.fst) (G,A) differentiableAt_fst
  have hd (k : Fin n) : DifferentiableAt ℝ (fun p : P ↦ p.2 k) (G,A) :=
    differentiableAt_pi.mp differentiableAt_snd k
  have h : DifferentiableAt ℝ (fun p : P ↦ traceTensorSquare p.1 p.1 p.2) (G,A) := by
    simp only [traceTensorSquare_indices]
    refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun l _ ↦
      DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun r _ ↦ ?_
    exact ((((differentiableAt_matrix_entry hinv i j).mul
      (differentiableAt_matrix_entry hinv k l)).mul
      (differentiableAt_matrix_entry hinv r q)).mul
      (differentiableAt_matrix_entry (hd k) q i)).mul
      ((starL ℝ).toContinuousLinearMap.differentiableAt.comp (G,A)
        (differentiableAt_matrix_entry (hd l) r j))
  exact Complex.reCLM.differentiableAt.comp (G,A) h

/-- Freeze the three inverse-metric factors at a point with vanishing
metric derivative. The tensor itself may have arbitrary first variation. -/
theorem fderiv_traceTensorSquare_eq_of_flat_jet {G : V → M} {A : V → Fin n → M} {z : V}
    (hG : DifferentiableAt ℝ G z) (hA : DifferentiableAt ℝ A z) (hp : (G z).PosDef)
    (hflat : fderiv ℝ G z = 0) :
    fderiv ℝ (fun y ↦ (traceTensorSquare (G y) (G y) (A y)).re) z =
      fderiv ℝ (fun y ↦ (traceTensorSquare (G z) (G z) (A y)).re) z := by
  have h := (differentiableAt_traceTensorSquare_re hp (A z)).hasFDerivAt
  have hzero : HasFDerivAt G 0 z := hflat ▸ hG.hasFDerivAt
  have hc := hasFDerivAt_const (𝕜 := ℝ) (G z) z
  exact (h.comp (f := fun y ↦ (G y,A y)) z (hzero.prodMk hA.hasFDerivAt)).fderiv.trans
    (h.comp (f := fun y ↦ (G z,A y)) z (hc.prodMk hA.hasFDerivAt)).fderiv.symm

/-- The real derivative of the metric in a moving frame vanishes if the
frame has identity value and its first variation cancels that of the metric. -/
theorem fderiv_frame_eq_zero {G J : V → M} {z : V} (hG : DifferentiableAt ℝ G z)
    (hJ : DifferentiableAt ℝ J z) (hj : J z = 1)
    (h : ∀ v, (fderiv ℝ J z v)ᴴ * G z + fderiv ℝ G z v + G z * fderiv ℝ J z v = 0) :
    fderiv ℝ (fun y ↦ (J y)ᴴ * G y * J y) z = 0 := by
  let L : M →L[ℝ] M := (starL ℝ).toContinuousLinearMap
  have hd : HasFDerivAt (fun y ↦ (J y)ᴴ) (L.comp (fderiv ℝ J z)) z :=
    L.hasFDerivAt.comp z hJ.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  rw [fderiv_matrix_mul_apply (differentiableAt_matrix_mul hd.differentiableAt hG) hJ,
    fderiv_matrix_mul_apply hd.differentiableAt hG, hd.fderiv, hj, conjTranspose_one,
    one_mul, one_mul, Matrix.mul_one, ContinuousLinearMap.comp_apply]
  exact h v

end KAWA
