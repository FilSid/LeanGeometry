module

public import LeanGeometry.Ilmanen1995.SheetGraphRestriction
public import LeanGeometry.Ilmanen1995.UnitGraphDisks
import all LeanGeometry.Ilmanen1995.UnitGraphDisks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Convex disk domains in balls with displaced centers -/

namespace LeanGeometry.Ilmanen1995

open Set Metric
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z : Set E} {p q : E} {L : Submodule ℝ E} {H : L → E} {r s t δ : ℝ}

private theorem convex_offset_sublevel
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hδ : δ ≤ 1 / 2)
    (hr : 0 < r) (hp : p ∈ ball q t) (ht : t ≤ r / 2) :
    Convex ℝ (ball (0 : L) (s/2) ∩ (fun a : L ↦ p + (a : E) + H a) ⁻¹' ball q t) := by
  obtain ⟨_, _, _, D, ho, hi, _, _, hc, hn, hb⟩ := h
  let G : L → E := fun a ↦ H a + (p - q)
  have hG : fderiv ℝ G = fderiv ℝ H := by
    ext1 x
    exact fderiv_add_const _
  have hc' (a : L) (ha : a ∈ ball (0 : L) (s/2)) : ContDiffAt ℝ ∞ G a :=
    (hc.contDiffAt (ho.mem_nhds (hi ha))).add contDiffAt_const
  have hz : 0 < t := (dist_nonneg.trans_lt (mem_ball.mp hp))
  rw [mem_ball, dist_eq_norm] at hp
  have hbounds (a : L) (ha : a ∈ ball (0 : L) (s/2)) :
      ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ G) a) ≤ (1/2) / r ∧ 2 * ‖G a‖ * ((1/2) / r) ≤ 1 := by
    have ha' := hi ha
    have hsum := (hb a ha' a ha' a ha' a ha').trans hδ
    have hh : 0 ≤ ‖H a‖ / r := by positivity
    have hd := norm_nonneg (fderiv ℝ H a)
    have hd' := mul_nonneg hr.le (sq_nonneg ‖fderiv ℝ H a‖)
    have hdd : 0 ≤ r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) a) :=
      mul_nonneg hr.le (ContinuousLinearMap.opNorm_nonneg _)
    change ‖H a‖ / r + ‖fderiv ℝ H a‖ + r * ‖fderiv ℝ H a‖ ^ 2 +
      r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) a) ≤ 1/2 at hsum
    constructor
    · rw [hG, le_div_iff₀' hr]
      linarith only [hsum, hh, hd, hd']
    rw [← mul_div_assoc, div_le_iff₀ hr]
    have hha := (div_le_iff₀ hr).mp
      (show ‖H a‖ / r ≤ 1/2 by linarith only [hsum, hd, hd', hdd])
    unfold G
    linarith only [norm_add_le (H a) (p - q), hha, hp, ht]
  have hv := convexOn_graph_sq (convex_ball (0 : L) (s/2)) hc'
    (by positivity : 0 ≤ (1/2) / r)
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hv' : ConvexOn ℝ (ball (0 : L) (s/2))
      (fun a ↦ ‖a‖ ^ 2 + ‖G a‖ ^ 2 + 2 * ⟪(a : E), p - q⟫_ℝ) := by
    refine ⟨hv.1, ?_⟩
    intro x hx y hy a b ha hb' hab
    have hxy := hv.2 hx hy ha hb' hab
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, inner_add_left,
      real_inner_smul_left, smul_eq_mul] at hxy ⊢
    linarith only [hxy]
  convert hv'.convex_lt (t ^ 2) using 1
  ext a
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine and_congr_right fun ha ↦ ?_
  rw [mem_ball, dist_eq_norm, show p + (a : E) + H a - q = (a : E) + G a by unfold G; abel,
    ← sq_lt_sq₀ (norm_nonneg _) hz.le, norm_add_sq_real]
  unfold G
  rw [inner_add_right, (L.mem_orthogonal _).mp (hn a (hi ha)) a a.property, zero_add]
  rw [add_right_comm]
  rfl

variable [FiniteDimensional ℝ E]

/-- A ball centered at a different point cuts out a convex graph disk
whenever it contains the chart center and fits inside the inner half
of the chart ball. No closedness assumption is needed on the sheet. -/
public theorem HasGraphEstimateOnBall.offset_disk
    (h : HasGraphEstimateOnBall Z p L H r s δ) (hδ : δ ≤ 1 / 2)
    (hr : 0 < r) (hp : p ∈ ball q t) (ht : t ≤ r / 2) (hs : t ≤ s / 4) :
    ∃ Ω : Set L, IsOpen Ω ∧ 0 ∈ Ω ∧ Ω ⊆ ball 0 (s/2) ∧
      Ω = ball (0 : L) (s/2) ∩ (fun a : L ↦ p + (a : E) + H a) ⁻¹' ball q t ∧
      Convex ℝ Ω ∧ StarConvex ℝ (0 : L) Ω ∧ IsConnected Ω ∧ ContractibleSpace Ω ∧
      (fun a : L ↦ p + (a : E) + H a) '' Ω = Z ∩ ball q t ∧
      ContDiffOn ℝ ∞ H Ω ∧ (∀ a ∈ Ω, H a ∈ Lᗮ) ∧
      (∀ a ∈ Ω, ∀ b ∈ Ω, ∀ c ∈ Ω, ∀ d ∈ Ω,
        ‖H a‖ / r + ‖fderiv ℝ H b‖ + r * ‖fderiv ℝ H c‖ ^ 2 +
          r * ContinuousLinearMap.opNorm (fderiv ℝ (fderiv ℝ H) d) ≤ δ) ∧
      (∃ e : Ω ≃ₜ ↥(Z ∩ ball q t), ∀ a : Ω, (e a : E) = p + (a.val : E) + H a) ∧
      Nonempty (↥(Z ∩ ball q t) ≃ₜ ↥(ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  have hcv := convex_offset_sublevel h hδ hr hp ht
  obtain ⟨hL, h0, _, D, _, hi, _, he, hc, hn, hb⟩ := h
  let F := fun a : L ↦ p + (a : E) + H a
  let Ω := ball (0 : L) (s/2) ∩ F ⁻¹' ball q t
  have hsub : Ω ⊆ D := inter_subset_left.trans hi
  have hpos : 0 < s/2 := by linarith [dist_nonneg (x := p) (y := q), mem_ball.mp hp]
  have hF : ContinuousOn F (ball 0 (s/2)) :=
    (continuousOn_const.add L.subtypeL.continuous.continuousOn).add (hc.mono hi).continuousOn
  have ho : IsOpen Ω := hF.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hz : 0 ∈ Ω := ⟨mem_ball_self hpos, show F 0 ∈ ball q t by simpa [F, h0] using hp⟩
  have him : F '' Ω = Z ∩ ball q t := by
    change F '' D = Z ∩ ball p s at he
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨(show F a ∈ Z ∩ ball p s from he ▸ mem_image_of_mem F (hsub ha)).1, ha.2⟩
    rintro x ⟨hx, hq⟩
    have hxp : dist x p < s / 2 := by
      linarith only [mem_ball.mp hp, mem_ball.mp hq, dist_triangle x q p, dist_comm p q, hs]
    have hxD : x ∈ F '' D := he.symm ▸ ⟨hx, mem_ball.mpr (by linarith only [hxp, hpos])⟩
    obtain ⟨a, ha, rfl⟩ := hxD
    refine ⟨a, ⟨?_, hq⟩, rfl⟩
    have ha' : ‖a‖ ≤ dist (F a) p := by
      rw [dist_eq_norm, show F a - p = (a : E) + H a by unfold F; abel,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
        (L.mem_orthogonal _).mp (hn a ha) a a.property, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact mem_ball_zero_iff.mpr (ha'.trans_lt hxp)
  have hy : Z ∩ ball q t ∩ ball p s = Z ∩ ball q t := by
    apply inter_eq_self_of_subset_left
    intro x hx
    apply mem_ball.mpr
    linarith only [mem_ball.mp hp, mem_ball.mp hx.2, dist_triangle x q p, dist_comm p q, hs, hpos]
  have hhome := graph_homeomorph (p := p) (H := H) (him.trans hy.symm)
    (hc.mono hsub).continuousOn (fun a ha ↦ hn a (hsub ha))
  rw [hy] at hhome
  obtain ⟨e, he'⟩ := hhome
  obtain ⟨i⟩ := convex_domain_disk hL ho hz hcv (show Ω ⊆ ball 0 (s/2) from inter_subset_left)
  exact ⟨Ω, ho, hz, inter_subset_left, rfl, hcv, hcv.starConvex hz, hcv.isConnected ⟨0, hz⟩,
    hcv.contractibleSpace ⟨0, hz⟩, him, hc.mono hsub, fun a ha ↦ hn a (hsub ha),
    fun a ha b hb' c hC d hd ↦ hb a (hsub ha) b (hsub hb') c (hsub hC) d (hsub hd),
    ⟨e, he'⟩, ⟨e.symm.trans i⟩⟩

end LeanGeometry.Ilmanen1995
