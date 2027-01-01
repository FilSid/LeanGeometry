module

public import LeanGeometry.Ilmanen1995.BranchPotential
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite order growth for isolated conformal shrinker zeros

A logarithmic maximum principle comparison on a punctured disk rules out
vanishing faster than every power. No analyticity or assumed branch order
is used.
-/

namespace LeanGeometry.Ilmanen1995

open Filter InnerProductSpace Laplacian Metric Set Topology TauCeti
open scoped ContDiff InnerProductSpace

private theorem annular_comparison {u : ℂ → ℝ} {a R b m : ℝ}
    (ha : 0 < a)
    (hs : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → ContDiffAt ℝ 2 u z ∧ 0 ≤ Δ u z)
    (hin : ∀ z : ℂ, ‖z‖ = a → u z - b * Real.log ‖z‖ ≤ m)
    (hout : ∀ z : ℂ, ‖z‖ = R → u z - b * Real.log ‖z‖ ≤ m)
    (w : ℂ) (hwa : a ≤ ‖w‖) (hwR : ‖w‖ ≤ R) : u w - b * Real.log ‖w‖ ≤ m := by
  let K := closedBall (0 : ℂ) R \ ball 0 a
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hmem (z : ℂ) : z ∈ K ↔ ‖z‖ ≤ R ∧ a ≤ ‖z‖ := by simp [K]
  let v := fun z : ℂ ↦ Real.log ‖z‖
  have hsub (z) (hz : z ∈ K) :
      ContDiffAt ℝ 2 (u - b • v) z ∧ 0 ≤ Δ (u - b • v) z := by
    have h := (hmem z).mp hz
    have hp := ha.trans_le h.2
    have hv : HarmonicAt v z := (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm
      (norm_pos_iff.mp hp)
    obtain ⟨hu,hΔ⟩ := hs z hp h.1
    have hsm : ContDiffAt ℝ 2 (b • v) z := contDiffAt_const.smul hv.1
    refine ⟨hu.sub hsm, ?_⟩
    rw [hu.laplacian_sub hsm, laplacian_smul b hv.1, hv.2.self_of_nhds]
    simpa using hΔ
  have hbd (z) (hz : z ∈ frontier K) : (u - b • v) z ≤ m := by
    have hm := (hmem z).mp (hK.isClosed.frontier_subset hz)
    rcases hm.1.eq_or_lt with h|h
    · exact hout z h
    rcases hm.2.eq_or_lt with h'|h'
    · exact hin z h'.symm
    exfalso
    apply hz.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h),
      continuous_norm.continuousAt.eventually (lt_mem_nhds h')] with y hy hy'
    exact (hmem y).mpr ⟨le_of_lt hy,le_of_lt hy'⟩
  exact le_of_laplacian_nonneg_le_frontier hK
    (fun z hz ↦ (hsub z hz).1.continuousAt.continuousWithinAt)
    (fun z hz ↦ (hsub z (interior_subset hz)).1)
    (fun z hz ↦ (hsub z (interior_subset hz)).2) (fun z ↦ hbd z) ((hmem w).mpr ⟨hwR,hwa⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An isolated zero of a conformal map satisfying a quadratic Laplacian
bound cannot be smaller than every power throughout a neighbourhood. -/
public theorem exists_frequent_power_lt_of_conformal {G : ℂ → E} {B : ℝ}
    (hB : 0 ≤ B) (hc : ContinuousAt G 0) (h0 : G 0 = 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), G z ≠ 0 ∧ ContDiffAt ℝ 2 G z ∧
      ‖fderiv ℝ G z 1‖ = ‖fderiv ℝ G z Complex.I‖ ∧
      ⟪fderiv ℝ G z 1, fderiv ℝ G z Complex.I⟫_ℝ = 0 ∧
      ‖Δ G z‖ ≤ B * ‖fderiv ℝ G z‖ ^ 2) :
    ∃ n : ℕ, ∃ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ ^ n < ‖G z‖ := by
  let u (z : ℂ) := branchPotential B (‖G z‖ ^ 2)
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 ∧ (0 < ‖z‖ →
      0 < ‖G z‖ ∧ ‖G z‖ ≤ 1 ∧ ContDiffAt ℝ 2 u z ∧ 0 ≤ Δ u z) := by
    have h₁ := hc.norm.eventually (gt_mem_nhds (by simp [h0] : ‖G 0‖ < 1))
    have h₂ := (hc.norm.const_mul B).eventually (gt_mem_nhds
      (by norm_num [h0] : B * ‖G 0‖ < 1 / 2))
    filter_upwards [eventually_nhdsWithin_iff.mp h, h₁, h₂, ball_mem_nhds (0 : ℂ) zero_lt_one]
      with z hz h1 h2 hz1
    refine ⟨mem_ball_zero_iff.mp hz1, fun hp ↦ ?_⟩
    obtain ⟨hnz,hG,hn,ho,hΔ⟩ := hz (norm_pos_iff.mp hp)
    have hp' := norm_pos_iff.mpr hnz
    exact ⟨hp', le_of_lt h1, (branchPotential_smooth B (sq_pos_of_pos hp')).comp z (f := fun y ↦ ‖G y‖ ^ 2) (hG.norm_sq ℝ),
      laplacian_branchPotential_nonneg hG hp' hn ho hB (le_of_lt h2) hΔ⟩
  obtain ⟨R,hR,hprop⟩ := Metric.mem_nhds_iff.mp he
  let b := R / 2
  have hb := half_pos hR
  have hball (z : ℂ) (hz : ‖z‖ ≤ b) : ‖z‖ < 1 ∧ (0 < ‖z‖ →
      0 < ‖G z‖ ∧ ‖G z‖ ≤ 1 ∧ ContDiffAt ℝ 2 u z ∧ 0 ≤ Δ u z) :=
    hprop (mem_ball_zero_iff.mpr (hz.trans_lt (half_lt_self hR)))
  let w : ℂ := ↑(b / 2)
  have hw : ‖w‖ = b / 2 := by rw [show w = (↑(b / 2) : ℂ) from rfl,
    Complex.norm_real, Real.norm_of_nonneg (half_pos hb).le]
  have hw₀ : 0 < ‖w‖ := hw.symm ▸ half_pos hb
  have hwb : ‖w‖ < b := hw.trans_lt (half_lt_self hb)
  have hb' : b < 1 := by
    have hh : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb.le]
    exact hh.symm.trans_lt (hball _ hh.le).1
  have hg : 0 < 2 * (Real.log b - Real.log ‖w‖) :=
    mul_pos two_pos (sub_pos.mpr (Real.log_lt_log hw₀ hwb))
  obtain ⟨n,hn⟩ := exists_nat_gt ((4 * B - u w) / (2 * (Real.log b - Real.log ‖w‖)))
  rw [div_lt_iff₀ hg] at hn
  refine ⟨n, ?_⟩
  by_contra hf
  have hle : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖G z‖ ≤ ‖z‖ ^ n :=
    (not_frequently.mp hf).mono fun _ h' ↦ le_of_not_gt h'
  obtain ⟨a,ha,hsmall⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hle)
  let t := min (a / 2) ‖w‖
  have ht : 0 < t := lt_min (half_pos ha) hw₀
  have htw : t ≤ ‖w‖ := min_le_right _ _
  have hta : t < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hcomp : u w - 2 * n * Real.log ‖w‖ ≤ 4 * B - 2 * n * Real.log b := by
    refine annular_comparison ht (fun z hz hzb ↦ ((hball z hzb).2 hz).2.2) ?_ ?_ w htw hwb.le
    · intro z hzt
      have hz := hzt.symm ▸ ht
      have hgz : ‖G z‖ ≤ ‖z‖ ^ n :=
        hsmall (mem_ball_zero_iff.mpr (hzt.trans_lt hta)) (norm_pos_iff.mp hz)
      obtain ⟨hp,hg',_⟩ := (hball z (hzt.le.trans (htw.trans hwb.le))).2 hz
      have hlog := Real.log_le_log hp hgz
      rw [Real.log_pow] at hlog
      unfold u branchPotential
      rw [Real.sqrt_sq hp.le, Real.log_pow]
      push_cast
      linarith only [hlog, mul_le_mul_of_nonneg_left hg' hB,
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (Real.log_neg hb hb').le]
    · intro z hzb
      obtain ⟨hp,hg',_⟩ := (hball z hzb.le).2 (hzb.symm ▸ hb)
      unfold u branchPotential
      rw [Real.sqrt_sq hp.le, Real.log_pow, hzb]
      push_cast
      linarith only [Real.log_nonpos hp.le hg', mul_le_mul_of_nonneg_left hg' hB]
  linarith only [hcomp, hn]

end LeanGeometry.Ilmanen1995
