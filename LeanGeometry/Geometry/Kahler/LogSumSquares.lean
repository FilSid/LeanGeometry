module

public import LeanGeometry.Geometry.Kahler.RicciDensity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # Semipositivity of the logarithm of a sum of squares

At a point z where the holomorphic coordinates have no common zero,
project them onto their value at z. The scalar holomorphic function so
obtained gives a pluriharmonic lower support for the logarithm, by
Cauchy–Schwarz. This also treats points where individual coordinates
vanish.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped ContDiff Topology ComplexOrder MatrixOrder ComplexConjugate

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => (Fin n → ℂ)

private theorem ddc_nonpos_at_max {F : V → ℝ} {z : V} (hF : ContDiffAt ℝ 2 F z)
    (hm : IsLocalMax F z) (v : V) : localDDC F z ![v, I • v] ≤ 0 := by
  have h : leviMatrix (fderiv ℝ (fderiv ℝ F) z) ≤ 0 :=
    chartHessian_nonpos (ι := Fin n) (f := F) (x := z) hF hm
  have hq := (Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr h)).dotProduct_mulVec_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, Complex.nonpos_iff] at hq
  rw [localDDC, extDeriv_dC_apply_I hF]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hq.1

private theorem projection_bound (u v : ι → ℂ) :
    Complex.normSq (∑ i, conj (u i) * v i) ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [Complex.norm_mul, Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)

private theorem sum_sq_pos {u : ι → ℂ} (hu : u ≠ 0) : 0 < ∑ i, ‖u i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i,
    pow_pos (norm_pos_iff.mpr hi) 2⟩

/-- The logarithm of a sum of squares of holomorphic functions has
semipositive complex Hessian wherever the tuple is nonzero. -/
theorem localDDC_log_sum_sq_nonneg {h : V → ι → ℂ} {z : V}
    (hh : ContDiffAt ℂ ω h z) (hz : h z ≠ 0) (v : V) :
    0 ≤ localDDC (fun y ↦ Real.log (∑ i, ‖h y i‖ ^ 2)) z ![v, I • v] := by
  let Q (y : V) := ∑ i, ‖h y i‖ ^ 2
  let g (y : V) := ∑ i, conj (h z i) * h y i
  have hq : 0 < Q z := sum_sq_pos hz
  have hg : ContDiffAt ℂ ω g z :=
    ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_pi.mp hh i)
  have hQ : ContDiffAt ℝ 2 Q z := ContDiffAt.sum fun i _ ↦
    (((contDiffAt_pi.mp hh i).restrict_scalars ℝ).of_le (by simp)).norm_sq ℂ
  have he : g z = (Q z : ℂ) := by
    simp only [g, Q, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  have hn : g z ≠ 0 := by rw [he]; exact_mod_cast hq.ne'
  let F := fun y ↦ Real.log (Complex.normSq (g y))
  let G := fun y ↦ Real.log (Q y)
  have hF : ContDiffAt ℝ 2 F z := (contDiffAt_log_normSq hg hn).of_le (by simp)
  have hG : ContDiffAt ℝ 2 G z := hQ.log hq.ne'
  have hm : IsLocalMax (F - G) z := by
    change ∀ᶠ y in 𝓝 z, F y - G y ≤ F z - G z
    have eq : F z - G z = Real.log (Q z) := by
      simp only [F, G, he, Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hq, Real.log_pow, Nat.cast_ofNat]
      ring
    rw [eq]
    filter_upwards [hg.continuousAt.eventually_ne hn, hQ.continuousAt.eventually_ne hq.ne']
      with y hy hy'
    rw [sub_le_iff_le_add]
    change Real.log (Complex.normSq (g y)) ≤ Real.log (Q z) + Real.log (Q y)
    rw [← Real.log_mul hq.ne' hy']
    exact Real.log_le_log (Complex.normSq_pos.mpr hy) (projection_bound (h z) (h y))
  have hd := ddc_nonpos_at_max (F := F - G) (hF.sub hG) hm v
  have h0 : localDDC F z = 0 := extDeriv_dC_log_normSq_zero hg hn
  rw [localDDC_sub hF hG, h0, zero_sub, ContinuousAlternatingMap.neg_apply, neg_nonpos] at hd
  exact hd

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}

/-- A nonnegative form on complex lines has nonnegative trace with
respect to a positive metric at the same point. -/
theorem IsPositiveForm.trace_nonneg_of_nonneg (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hb : ∀ v, 0 ≤ b.val e z ![v, I • v]) :
    0 ≤ ((metricMatrix w e z)⁻¹ * metricMatrix b e z).trace.re := by
  have hH := metricMatrix_isHermitian b e hz
  have hB : (metricMatrix b e z).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    have h := hb v
    rw [metricMatrix_eval _ e hz, mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im] at h
    exact Complex.nonneg_iff.mpr ⟨(mul_nonneg_iff_of_pos_left zero_lt_two).mp h,
      (Complex.conj_eq_iff_im.mp (star_hermitian_pairing hH v v)).symm⟩
  have ht := trace_inv_mul_nonpos (neg_nonpos.mpr hB.nonneg) (hw.posDef e hz)
  rw [Matrix.mul_neg, trace_neg, neg_nonpos] at ht
  exact (Complex.nonneg_iff.mp ht).1

end LeanGeometry.Kahler
