module

public import LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.AffineHeightMeanValue
import all LeanGeometry.Ilmanen1995.ScalarHeightImprovement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Summable corrections and a three-halves height bound -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

namespace SurfaceHeight

variable {W : Measure (SurfaceVarifoldPoint E)} [IsFiniteMeasureOnCompacts W]
variable {c δ H r : ℝ} {y : E}

private theorem iterate_improvement
    (h : IsWeakStaticSurfaceShrinker W)
    (h0 : Disk W c δ H y r)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192)
    (hδ : δ ≤ s^3/32) (hb : 0 < b) (hb' : b ≤ 1/64) (hdr : H*r ≤ s^3*b/32)
    {v : E} (hv : ‖v‖ ≤ 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v,x-y⟫_ℝ| ≤ b*r) :
    ∃ f : ℕ → E, f 0 = v ∧ (∀ n, dist (f n) (f (n+1)) ≤ 32*b*s^n) ∧
    ∀ n, ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y ((s^n)^2*r) →
      |⟪f n,x-y⟫_ℝ| ≤ (s^n*b)*((s^n)^2*r) := by
  let good (n : ℕ) (w : E) := ‖w‖ ≤ 2 - 64*(s^n*b) ∧
    ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y ((s^n)^2*r) →
      |⟪w,x-y⟫_ℝ| ≤ (s^n*b)*((s^n)^2*r)
  have init : good 0 v := by
    simp only [good,pow_zero,one_pow,one_mul]
    exact ⟨by linarith,ha⟩
  have step (n : ℕ) (w : E) (hg : good n w) :
      ∃ w' : E, dist w w' ≤ 32*b*s^n ∧ good (n+1) w' := by
    have hr := h0.radius
    have hsn := pow_le_one₀ hs.le (by linarith : s ≤ 1) (n := n)
    have hp : 0 < (s^n)^2*r := by positivity
    have hl : (s^n)^2 ≤ s^n := sq_le (by positivity) hsn
    have hle : (s^n)^2*r ≤ r := mul_le_of_le_one_left hr.le (hl.trans hsn)
    have hH := (add_nonneg (norm_nonneg _) hr.le).trans h0.drift
    have hab : H*((s^n)^2*r) ≤ s^3*(s^n*b)/32 := by
      calc
        _ = (s^n)^2*(H*r) := by ring
        _ ≤ s^n * (s^3*b/32) := by gcongr
        _ = _ := by ring
    obtain ⟨a,hd,hg'⟩ := improve h (h0.subdisk hp hle)
      (fun z hz hz' ↦ (hw z hz (Metric.ball_subset_ball hle hz')).subdisk hp hle)
      hs hs' hδ (mul_pos (pow_pos hs _) hb)
      ((mul_le_of_le_one_left hb.le hsn).trans (by linarith)) hab
      (hg.1.trans (sub_le_self _ (by positivity))) hg.2
    refine ⟨a,?_,?_,?_⟩
    · rw [dist_eq_norm]
      exact hd.trans_eq (by ring)
    · have hns := mul_le_mul_of_nonneg_right (by linarith : s ≤ 1/2)
        (mul_nonneg (pow_nonneg hs.le n) hb.le)
      rw [pow_succ]
      linarith only [norm_sub_norm_le a w,norm_sub_rev a w,hd,hg.1,hns]
    · rw [pow_succ' s n,mul_pow s (s^n),mul_assoc s _ b,mul_assoc (s^2) _ r]
      exact hg'
  choose! F hF using step
  let f : ℕ → E := Nat.rec v F
  have hg (n : ℕ) : good n (f n) := by
    induction n with
    | zero => exact init
    | succ n ih => exact (hF n (f n) ih).2
  exact ⟨f,rfl,fun n ↦ (hF n (f n) (hg n)).1,fun n ↦ (hg n).2⟩

private theorem limit_height
    (h : IsWeakStaticSurfaceShrinker W)
    (h0 : Disk W c δ H y r)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192)
    (hδ : δ ≤ s^3/32) (hb : 0 < b) (hb' : b ≤ 1/64) (hdr : H*r ≤ s^3*b/32)
    {v : E} (hv : ‖v‖ ≤ 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v,x-y⟫_ℝ| ≤ b*r) :
    ∃ w : E, ‖v-w‖ ≤ 64*b ∧ ∀ n : ℕ, ∀ x ∈ (surfaceVarifoldMass W).support,
      x ∈ Metric.ball y ((s^n)^2*r) →
      |⟪w,x-y⟫_ℝ| ≤ 65*b*s^n*((s^n)^2*r) := by
  obtain ⟨f,hf,hd,hg⟩ := iterate_improvement h h0 hw hs hs' hδ hb hb' hdr hv ha
  have hs1 : s < 1 := by linarith
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hs1 hd)
  have hl (n : ℕ) : ‖f n-w‖ ≤ 64*b*s^n := by
    rw [← dist_eq_norm]
    refine (dist_le_of_le_geometric_of_tendsto _ _ hs1 hd hw n).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr hs1)]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : s ≤ 1/2)
      (mul_nonneg hb.le (pow_nonneg hs.le n))]
  refine ⟨w,by simpa [hf] using hl 0,?_⟩
  intro n x hx hx'
  have hd := hg n x hx hx'
  rw [Metric.mem_ball,dist_eq_norm] at hx'
  have he : w = f n - (f n - w) := (sub_sub_cancel ..).symm
  rw [he,inner_sub_left]
  refine (abs_sub _ _).trans ((add_le_add hd ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hl n) hx'.le (norm_nonneg _) (by positivity)))).trans_eq ?_)
  ring

private theorem scale_cover {s d r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hd : 0 < d) (hr : d < r/2) :
    ∃ n : ℕ, d < (s^n)^2*r ∧ s^n ≤ (Real.sqrt (2/r) / s) * Real.sqrt d ∧
      (s^n)^2*r ≤ (2/s^2)*d := by
  have hr' : 0 < r := by linarith
  have hp : 0 < 2/r*d := by positivity
  have hle : 2/r*d ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ hr']; linarith
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near_of_lt_one hp hle (sq_pos_of_pos hs)
    ((sq_le hs.le hs'.le).trans_lt hs')
  rw [pow_succ' (s^2),← pow_mul,mul_comm 2 n,pow_mul] at h1
  rw [← pow_mul,mul_comm 2 n,pow_mul] at h2
  rw [div_mul_eq_mul_div,div_le_iff₀ hr'] at h2
  refine ⟨n,by linarith,?_,?_⟩
  · have h3 : s*s^n ≤ Real.sqrt (2/r*d) :=
      Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact h1.le)
    rw [Real.sqrt_mul (by positivity)] at h3
    rw [div_mul_eq_mul_div,le_div_iff₀' hs]
    exact h3
  · rw [div_mul_eq_mul_div,lt_div_iff₀ hr'] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀' (sq_pos_of_pos hs)]
    linarith

private theorem height_estimate
    (h : IsWeakStaticSurfaceShrinker W)
    (h0 : Disk W c δ H y r)
    (hw : ∀ z ∈ (surfaceVarifoldMass W).support, z ∈ Metric.ball y r → Disk W c δ H z r)
    {s b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8192)
    (hδ : δ ≤ s^3/32) (hb : 0 < b) (hb' : b ≤ 1/64) (hdr : H*r ≤ s^3*b/32)
    {v : E} (hv : ‖v‖ ≤ 1)
    (ha : ∀ x ∈ (surfaceVarifoldMass W).support, x ∈ Metric.ball y r →
      |⟪v,x-y⟫_ℝ| ≤ b*r) :
    ∃ w : E, ‖v-w‖ ≤ 64*b ∧ ∀ x ∈ (surfaceVarifoldMass W).support,
      x ∈ Metric.ball y (r/2) → |⟪w,x-y⟫_ℝ| ≤
        (65*b*(Real.sqrt (2/r)/s)*(2/s^2)) * Real.sqrt ‖x-y‖ * ‖x-y‖ := by
  obtain ⟨w,hd,he⟩ := limit_height h h0 hw hs hs' hδ hb hb' hdr hv ha
  refine ⟨w,hd,?_⟩
  intro x hx hx'
  rw [Metric.mem_ball,dist_eq_norm] at hx'
  by_cases hz : x = y
  · simp [hz]
  obtain ⟨n,h1,h2,h3⟩ := scale_cover hs (by linarith : s < 1)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) hx'
  have hr := h0.radius
  apply (he n x hx (by rwa [Metric.mem_ball,dist_eq_norm])).trans
  calc
    _ ≤ 65*b*((Real.sqrt (2/r)/s)*Real.sqrt ‖x-y‖)*((2/s^2)*‖x-y‖) := by gcongr
    _ = _ := by ring

end SurfaceHeight

end LeanGeometry.Ilmanen1995
