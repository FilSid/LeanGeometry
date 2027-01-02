module

public import LeanGeometry.Ilmanen1995.SheetCenterGraph
public import LeanGeometry.Ilmanen1995.SheetFrameHeight
public import LeanGeometry.Ilmanen1995.UnitGraphEstimates
import all LeanGeometry.Ilmanen1995.TangentGraphBounds
import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusSheetCount
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Uniform graph estimates in the tangent subspace at a prescribed scale -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q : E} {s r δ : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem prescribed_budget {L : Submodule ℝ E} {H : L → E} {S : Set E}
    (hs : 0 < s) (hr : s ≤ r) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (hL : Module.finrank ℝ L = 2) (hz : H 0 = 0) (hd : D H 0 = 0)
    (hH : ∀ a ∈ ball (0:L) (s / 102400), ContDiffAt ℝ ∞ H a ∧
      ContinuousLinearMap.opNorm (D (D H) a) ≤ 8192 * δ / s)
    (hn : ∀ a : L, H a ∈ Lᗮ)
    (hi : (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) (s / 102400) ⊆ S)
    (hc : S ∩ ball q (s / 102400) ⊆ (fun a : L ↦ q + (a : E) + H a) '' ball (0:L) (s / 102400)) :
    HasGraphEstimateOnBall S q L H r (s / 102400) ((2 + r + 8192 * (r / s)) * δ) := by
  let t := s / 102400
  let B := ball (0:L) t
  let F (a : L) := q + (a : E) + H a
  let Ω := B ∩ F ⁻¹' ball q t
  have hC : 0 ≤ 8192 * δ / s := by positivity
  have hgrad (a : L) (ha : a ∈ B) : ‖D H a‖ ≤ δ := by
    refine (TangentGraph.gradient_bound hd hH ha).trans ?_
    have ha' : ‖a‖ < s / 102400 := mem_ball_zero_iff.mp ha
    refine (mul_le_mul_of_nonneg_left ha'.le hC).trans ?_
    field_simp
    linarith
  have hheight (a : L) (ha : a ∈ B) : ‖H a‖ ≤ δ * ‖a‖ := by
    have hh := (convex_ball (0:L) t).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hH x hx).1.differentiableAt (by simp)) hgrad (mem_ball_self (by positivity)) ha
    simpa only [hz, sub_zero] using hh
  have hΩ : IsOpen Ω := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have hF : ContinuousAt F a :=
      (continuousAt_const.add L.subtypeL.continuous.continuousAt).add (hH _ ha.1).1.continuousAt
    exact inter_mem (isOpen_ball.mem_nhds ha.1) (hF.preimage_mem_nhds (isOpen_ball.mem_nhds ha.2))
  refine ⟨hL, hz, hd, Ω, hΩ, ?_, inter_subset_left, ?_, ?_, fun a _ ↦ hn a, ?_⟩
  · intro a ha
    have ha' : ‖a‖ < t / 2 := mem_ball_zero_iff.mp ha
    have haB : a ∈ B := mem_ball_zero_iff.mpr (by linarith [norm_nonneg a])
    refine ⟨haB, mem_ball.mpr ?_⟩
    change dist (q + (a : E) + H a) q < t
    rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    change ‖a‖ + ‖H a‖ < t
    linarith [hheight a haB, mul_le_mul_of_nonneg_right hδ' (norm_nonneg a), norm_nonneg a]
  · change F '' Ω = S ∩ ball q t
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨hi (mem_image_of_mem _ ha.1), ha.2⟩
    · intro y hy
      obtain ⟨a, ha, he⟩ := hc hy
      exact ⟨a, ⟨ha, show F a ∈ ball q t from by rw [show F a = y from he]; exact hy.2⟩, he⟩
  · exact fun a ha ↦ (hH _ ha.1).1.contDiffWithinAt
  · intro a ha b hb c hc' d hd'
    have h₁ : ‖H a‖ / r ≤ δ := by
      rw [div_le_iff₀ (hs.trans_le hr)]
      exact (hheight a ha.1).trans (mul_le_mul_of_nonneg_left
        (by linarith [show ‖a‖ < s / 102400 from mem_ball_zero_iff.mp ha.1]) hδ)
    have h₂ : ‖D H c‖ ^ 2 ≤ δ := by
      exact (pow_le_pow_left₀ (norm_nonneg _) (hgrad c hc'.1) 2).trans
        (by nlinarith)
    have h₃ := mul_le_mul_of_nonneg_left (hH d hd'.1).2 (hs.le.trans hr)
    rw [show r * (8192 * δ / s) = 8192 * (r/s) * δ by ring] at h₃
    linarith only [h₁, hgrad b hb.1, mul_le_mul_of_nonneg_left h₂ (hs.le.trans hr), h₃]

variable [MeasurableSpace E] [BorelSpace E] {p : E} {η ε : ℝ} {m : ℕ}
    {W : Measure (SurfaceVarifoldPoint E)} {V : Fin m → Measure (SurfaceVarifoldPoint E)}
    {θ : E → ℝ} {A : Set E} {τ : A → SurfacePlane E}

/-- At every prescribed radius satisfying the sheet hypotheses, the entire
inner support is a smooth normal graph over a two-plane. The four-point
budget controls height, slope, squared slope and Hessian simultaneously.
The outer normalization radius can be larger than the sheet radius. -/
public theorem HasLocalUnitSheets.prescribed_graph_estimate
    (hc : HasLocalUnitSheets W θ p s η V) (hg : HasSurfaceTangentGraph W A θ τ)
    (hη : 0 < η) (j : Fin m) (hdim : Module.finrank ℝ E = 3)
    (hsmall : s * (‖p‖ + s) ≤ ε) (hε : ε ≤ 1/1024)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512)
    (herr : ε ^ 2 + 2048 * (324 * (η + ε / 128)) ≤ δ ^ 2)
    (hq : q ∈ (surfaceVarifoldMass (V j)).support ∩ ball p (s/8)) (hr : s ≤ r) :
    ∃ (L : Submodule ℝ E) (H : L → E), HasGraphEstimateOnBall (surfaceVarifoldMass (V j)).support
      q L H r (s / 102400) ((2 + r + 8192 * (r / s)) * δ) := by
  obtain ⟨e, g, hp, hz, hclass, hi, hslope, hH, hcover⟩ :=
    hc.prescribed_center_graph hg hη j hdim hsmall hε hδ hδ' herr hq
  let t := s / 102400
  let z := frameCoord e q
  have hs := hc.1
  have ht : 0 < t := by unfold t; positivity
  have hsub : ball z t ⊆ ball z (3 * (s / 1024)) := ball_subset_ball (by unfold t; linarith)
  have him := (image_mono hsub).trans hi
  have hg' := hclass.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hsm : ContDiffOn ℝ ∞ g (ball z t) := by
    apply smooth_frame_graph_on_sheet e (B := ball p s) isOpen_ball (hg'.mono hsub) him
      (fun y hy ↦ hslope y (hsub hy))
    intro y hy
    apply hc.smooth_graph hg j
    refine ⟨him (mem_image_of_mem _ hy), mem_ball.mpr ?_⟩
    have hm := (convex_ball z t).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hg'.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt_one)
      (fun x hx ↦ hslope x (hsub hx)) (mem_ball_self ht) hy
    rw [Real.norm_eq_abs] at hm
    have hdist := norm_frameGraphParam_sub_le e hm
    rw [show frameGraphParam e g z = q from hp, ← dist_eq_norm, ← dist_eq_norm] at hdist
    have hyt : dist y z < s / 102400 := mem_ball.mp hy
    linarith [dist_triangle (frameGraphParam e g y) q p, mem_ball.mp hq.2]
  have hcov : (surfaceVarifoldMass (V j)).support ∩ ball q t ⊆ frameGraphParam e g '' ball z t := by
    intro x hx
    obtain ⟨y, _, hy⟩ := hcover hx
    have he : frameCoord e x = y := by rw [← hy, frameCoord_graph_apply]
    refine ⟨y, mem_ball.mpr ?_, hy⟩
    rw [← he, dist_eq_norm, show z = _ from rfl, ← map_sub]
    exact (norm_frameCoord_le e _).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.mp hx.2)
  obtain ⟨L, H, hL, h0, hd, hh, hn, hI, hC⟩ :=
    exists_normal_height_of_frame_patch e hdim ht hsm hp hz
      (by positivity : 0 ≤ 8192 * δ / s)
      (fun y hy ↦ (le_div_iff₀' hs).mpr (hH y (hsub hy))) him hcov
  exact ⟨L, H, prescribed_budget hs hr hδ hδ' hL h0 hd hh hn hI hC⟩

end LeanGeometry.Ilmanen1995
