module

public import LeanGeometry.GMT.QValued.DLSHarmonicAnalyticGradient
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Factorial bounds and convergence of the Taylor series -/

public section
noncomputable section
namespace LeanGeometry.QValued
open InnerProductSpace TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

variable {m n : ℕ} {U : Set (Source m)} {f : Source m → ℝ}
  {x y : Source m} {s r M : ℝ}
local notation "X" => Source m


/-- A factorial estimate on a fixed smaller ball. -/
theorem dls_harmonic_factorial_bound (h : HarmonicAt f x) :
    ∃ r C M : ℝ, 0 < r ∧ 0 < C ∧ 0 ≤ M ∧ HarmonicOnNhd f (closedBall x r) ∧
      ∀ y ∈ closedBall x r, ∀ k : ℕ,
        ‖iteratedFDeriv ℝ k f y‖ ≤ k.factorial * (C^k * M) := by
  let B := ‖f x‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  have hnear : ∀ᶠ u in 𝓝 x, ‖f u‖ < B :=
    h.1.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.eventually.and hnear)
  let r := R/2
  have hr : 0 < r := half_pos hR
  let c := (2^m * (m:ℝ) * 2) / r
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : HarmonicOnNhd f (closedBall x R) := fun _ hz => (hsub hz).1
  have hb (z : X) (hz : z ∈ closedBall x R) : ‖f z‖ ≤ B := (hsub hz).2.le
  have hs : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall (half_le_self hR.le)
  refine ⟨r, c * Real.exp 1 + 1, B, hr, by positivity,hB,hh.mono hs,?_⟩
  intro y hy k
  by_cases hk : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero,Nat.factorial_zero,Nat.cast_one,
      pow_zero,one_mul] using hb y (hs hy)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  let s := r / (2*k)
  have hs' : 0 < s := by unfold s; positivity
  have hu : closedBall y (2*k*s) ⊆ closedBall x R := by
    rw [show 2*k*s = r from mul_div_cancel₀ _ (by positivity : (2:ℝ)*k ≠ 0)]
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans
      (by unfold r at *; linarith [mem_closedBall.mp hy,mem_closedBall.mp hz]))
  have he : 2^m * (m:ℝ) / s = c*k := by
    unfold s c
    rw [div_div_eq_mul_div]
    ring
  have hpow : (k:ℝ)^k ≤ (Real.exp 1)^k * k.factorial := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp k hk'.le k)
  refine (dls_harmonic_iterated_bound hs' hB hh hb hu).trans ?_
  rw [he,mul_pow]
  calc
    _ ≤ c^k * ((Real.exp 1)^k * k.factorial) * B := by gcongr
    _ = (k.factorial:ℝ) * ((c * Real.exp 1)^k * B) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

variable {C : ℝ}

private def taylorSeries (f : X → ℝ) (x : X) : FormalMultilinearSeries ℝ X ℝ :=
  fun k => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x

private theorem coefficient_bound
    (hb : ∀ k : ℕ, ‖iteratedFDeriv ℝ k f x‖ ≤ k.factorial * (C^k * M)) (k : ℕ) :
    ‖taylorSeries f x k‖ ≤ C^k * M := by
  unfold taylorSeries
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hb k) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

private theorem taylor_estimate (hc : 0 < C) (hm : 0 ≤ M)
    (hh : ∀ t ∈ Icc (0:ℝ) 1, HarmonicAt f (x + t • y))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k f (x + t • y)‖ ≤ k.factorial * (C^k * M)) (k : ℕ) :
    ‖(∑ j ∈ Finset.range (k+1), taylorSeries f x j (fun _ => y)) - f (x+y)‖ ≤
      (2*C*‖y‖)^(k+1) * M := by
  have he := map_add_eq_sum_add_integral_iteratedFDeriv (f:=f) (n:=k) (x:=x) (y:=y)
    (fun t ht => by simpa only [Nat.cast_succ] using dls_harmonic_smooth (hh t ht) (k+1))
  rw [norm_sub_rev,he]
  simp only [taylorSeries,smul_apply,add_sub_cancel_left]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  let B := ((k+1).factorial:ℝ) * (C^(k+1) * M) * ‖y‖^(k+1)
  have hg (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖(1-t)^k • iteratedFDeriv ℝ (k+1) f (x + t • y) (fun _ => y)‖ ≤ B := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le))).trans ?_
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hb t ht' _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hg)
    (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)).trans ?_
  have hk : (k:ℝ)+1 ≤ 2^(k+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=k+1)).le
  unfold B
  rw [sub_zero,abs_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  calc
    _ = ((k:ℝ)+1) * ((C*‖y‖)^(k+1)*M) := by
      rw [mul_pow]
      have : (k.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ 2^(k+1) * ((C*‖y‖)^(k+1)*M) := by gcongr
    _ = _ := by rw [mul_assoc (2:ℝ) C, mul_pow]; ring



/-- Real harmonic functions in arbitrary Euclidean dimension are real
analytic. The local Taylor series has an explicit positive radius
obtained from the interior factorial bound. -/
theorem dls_harmonic_analyticAt (h : HarmonicAt f x) : AnalyticAt ℝ f x := by
  obtain ⟨r,C,M,hr,hC,hM,hh,hb⟩ := dls_harmonic_factorial_bound h
  let ρ : ℝ≥0 := ⟨min r (2*C)⁻¹,by positivity⟩
  have hρ : 0 < (ρ : ℝ) := by change 0 < min r (2*C)⁻¹; positivity
  have hle : (2*C) * ρ ≤ (1:ℝ) := by
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2*C)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  have hc := coefficient_bound (hb x (mem_closedBall_self hr.le))
  have hrad : (ρ:ℝ≥0∞) ≤ (taylorSeries f x).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ M
    intro n
    refine (mul_le_mul_of_nonneg_right (hc n) (by positivity)).trans ?_
    rw [mul_right_comm,← mul_pow]
    exact mul_le_of_le_one_left hM (pow_le_one₀ (by positivity) (by nlinarith))
  suffices hp : HasFPowerSeriesOnBall f (taylorSeries f x) x ρ from
    hp.hasFPowerSeriesAt.analyticAt
  refine ⟨hrad,by exact_mod_cast (show 0 < ρ from hρ),?_⟩
  intro y hy
  rw [eball_coe,mem_ball,dist_zero_right] at hy
  have hy' : ‖y‖ < r := hy.trans_le (min_le_left _ _)
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • y ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy'.le
  have hlt : 2*C*‖y‖ < 1 := (mul_lt_mul_of_pos_left hy (by positivity : 0 < 2*C)).trans_le hle
  have hs : Summable (fun n => ‖taylorSeries f x n (fun _ => y)‖) := by
    have hu : C * ‖y‖ < 1 := by nlinarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) hu).mul_right M)
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  rw [← tendsto_add_atTop_iff_nat 1,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (taylor_estimate hC hM (fun t h => hh _ (ht t h)) (fun t h => hb _ (ht t h))) ?_
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  simpa only [zero_mul] using ((tendsto_add_atTop_iff_nat 1).mpr hlim).mul_const M

end LeanGeometry.QValued
