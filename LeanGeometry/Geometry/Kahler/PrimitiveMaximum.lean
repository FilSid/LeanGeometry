module

public import LeanGeometry.Geometry.Kahler.VolumeRicci
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LeanGeometry.Geometry.Kahler.MixedRankOne
import LeanGeometry.Geometry.Complex.ChartMaximum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # Maximum principle on complex lines for limits of smooth primitives

On a disk a vanishing lower error in the complex Hessian suffices to
propagate a global maximum at one to the center. The comparison uses a
quadratic minus a logarithm on a compact superlevel set away from zero.
-/

public section
namespace LeanGeometry.Kahler

open Filter Set KAWA Real Matrix Metric
open scoped Topology ContDiff ComplexOrder MatrixOrder

local notation "L" => (Fin 1 → ℂ)
local notation "D" => closedBall (0 : L) 2

private noncomputable def barrier : L → ℝ :=
  (fun z : L ↦ ‖z 0‖ ^ 2) - (4 / log 4) • (fun z : L ↦ log (Complex.normSq (z 0)))

private theorem norm_coord (z : L) : ‖z‖ = ‖z 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm _ _)
  intro i
  rw [Subsingleton.elim i 0]

private theorem barrier_at {z : L} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 barrier z ∧ localDDC barrier z ![1,Complex.I • 1] = 2 := by
  have hn : z 0 ≠ 0 := by
    intro h
    exact hz (funext fun i ↦ by rw [Subsingleton.elim i 0, h]; rfl)
  have hh : ContDiffAt ℂ ω (fun y : L ↦ y 0) z := contDiffAt_pi.mp contDiffAt_id 0
  have hQ : ContDiffAt ℝ 2 (fun y : L ↦ ‖y 0‖ ^ 2) z :=
    ((hh.restrict_scalars ℝ).of_le (by simp)).norm_sq ℂ
  have hR : ContDiffAt ℝ 2 (fun y : L ↦ log (Complex.normSq (y 0))) z :=
    (contDiffAt_log_normSq hh hn).of_le (by simp)
  have hS : ContDiffAt ℝ 2 ((4 / log 4) • (fun y : L ↦ log (Complex.normSq (y 0)))) z :=
    hR.const_smul (4 / log 4)
  refine ⟨hQ.sub hS,?_⟩
  rw [barrier, localDDC_sub hQ hS, localDDC, localDDC, extDeriv_dC_smul,
    extDeriv_dC_log_normSq_zero hh hn, smul_zero, sub_zero, extDeriv_dC_eq hQ, leviValue_norm_sq]
  simp

private theorem barrier_one : barrier 1 = 1 := by simp [barrier]

private theorem barrier_outer {z : L} (hz : ‖z‖ = 2) : barrier z = 0 := by
  rw [norm_coord] at hz
  have hl : log 4 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 4)).ne'
  simp only [barrier,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.normSq_eq_norm_sq,hz,
    show (2 : ℝ) ^ 2 = 4 by norm_num,div_mul_cancel₀ _ hl,sub_self]

private theorem not_localMax_barrier {F : L → ℝ} {z : L} {ε : ℝ} (hz : z ≠ 0)
    (hd : ContDiffAt ℝ 2 F z) (h : -2 * ε < localDDC F z ![1, Complex.I • 1]) :
    ¬ IsLocalMax (F + ε • barrier) z := by
  intro hm
  obtain ⟨hb,hb'⟩ := barrier_at hz
  have hs : ContDiffAt ℝ 2 (ε • barrier) z := hb.const_smul ε
  have hd' : ContDiffAt ℝ 2 (F + ε • barrier) z := hd.add hs
  have hl : leviMatrix (fderiv ℝ (fderiv ℝ (F + ε • barrier)) z) ≤ 0 :=
    chartHessian_nonpos (ι := Fin 1) (f := F + ε • barrier) (x := z) (hd.add hs) hm
  have hq := (Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hl)).dotProduct_mulVec_nonneg 1
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_nonneg, Complex.nonpos_iff] at hq
  have hn : localDDC (F + ε • barrier) z ![1,Complex.I • 1] ≤ 0 := by
    rw [localDDC, extDeriv_dC_apply_I hd']
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two hq.1
  rw [localDDC, extDeriv_dC_add hd hs, extDeriv_dC_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hn
  unfold localDDC at hb' h
  rw [hb'] at hn
  linarith

/-- A uniform limit of smooth functions with asymptotically nonnegative
Levi forms on the closed disk of radius two attains its maximum at the
center if it attains it at one. -/
theorem eq_center_of_levi_limit {F : ℝ → L → ℝ} {g M : L → ℝ} {δ : ℝ → ℝ}
    (hlim : TendstoUniformlyOn F g atTop D) (hd : ∀ s z, z ∈ D → ContDiffAt ℝ 2 (F s) z)
    (hM : ContinuousOn M D) (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ s, 0 ≤ δ s)
    (hb : ∀ s z, z ∈ D → -(δ s * M z) ≤ localDDC (F s) z ![1, Complex.I • 1])
    (hmax : IsMaxOn g D 1) :
    g 0 = g 1 := by
  have h1 : (1 : L) ∈ D := by simp [mem_closedBall]
  have h0 : (0 : L) ∈ D := by simp
  have hc (s : ℝ) : ContinuousOn (F s) D := fun z hz ↦
    (hd s z hz).continuousAt.continuousWithinAt
  have hg := hlim.continuousOn (Eventually.of_forall hc).frequently
  by_contra hne
  obtain ⟨c,hc0,hc1⟩ := exists_between (lt_of_le_of_ne (hmax h0) hne)
  let K := {z ∈ D | c ≤ g z}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : L) 2).of_isClosed_subset
      (isClosed_closedBall.isClosed_le continuousOn_const hg) fun _ hz ↦ hz.1
  have h1K : (1 : L) ∈ K := ⟨h1,hc1.le⟩
  have hneK (z : L) (hz : z ∈ K) : z ≠ 0 := fun he ↦ hc0.not_ge (he ▸ hz.2)
  have hB : ContinuousOn barrier K :=
    fun z hz ↦ (barrier_at (hneK z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨p,_,hp⟩ := hK.exists_isMaxOn ⟨1,h1K⟩ hB
  have hp1 : 1 ≤ barrier p := barrier_one ▸ hp h1K
  let ε := (g 1 - c) / (barrier p + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hc1) (by linarith)
  have hε' : ε * (barrier p + 1) = g 1 - c := div_mul_cancel₀ _ (by linarith)
  obtain ⟨q,_,hq⟩ := (isCompact_closedBall (0 : L) 2).exists_isMaxOn ⟨1,h1⟩ hM
  have he : ∀ᶠ s in atTop, δ s * M q < 2 * ε := by
    have ht := hδ.mul_const (M q)
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s,hs,hs'⟩ := (he.and (Metric.tendstoUniformlyOn_iff.mp hlim (ε / 4)
    (by positivity))).exists
  have hF : ContinuousOn (F s + ε • barrier) K :=
    ((hc s).mono (show K ⊆ D from fun _ hz ↦ hz.1)).add (continuousOn_const.smul hB)
  obtain ⟨z,hz,hm⟩ := hK.exists_isMaxOn ⟨1,h1K⟩ hF
  have hzm : (F s + ε • barrier) 1 ≤ (F s + ε • barrier) z := hm h1K
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,barrier_one] at hzm
  have h1s := hs' 1 h1
  have hzs := hs' z hz.1
  rw [Real.dist_eq, abs_lt] at h1s hzs
  have hgt : g 1 + ε / 2 < g z + ε * barrier z := by linarith
  have hgz : c < g z := by
    have hbp := mul_le_mul_of_nonneg_left (hp hz) hε.le
    linarith
  have hDz : D ∈ 𝓝 z := by
    refine closedBall_mem_nhds_of_mem ?_
    have h := mem_closedBall.mp hz.1
    rw [dist_zero_right] at h
    rw [mem_ball, dist_zero_right]
    refine lt_of_le_of_ne h ?_
    intro heq
    rw [barrier_outer heq] at hgt
    linarith [show g z ≤ g 1 from hmax hz.1]
  have hKz : K ∈ 𝓝 z := by
    filter_upwards [hDz, (hg.continuousAt hDz).eventually (lt_mem_nhds hgz)] with x hx hx'
    exact ⟨hx,hx'.le⟩
  refine not_localMax_barrier (ε := ε) (hneK z hz) (hd s z hz.1) ?_ (hm.isLocalMax hKz)
  have hl := mul_le_mul_of_nonneg_left (hq hz.1) (hn s)
  exact lt_of_lt_of_le (by linarith) (hb s z hz.1)

end LeanGeometry.Kahler
