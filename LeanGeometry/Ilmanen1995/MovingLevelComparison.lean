module

public import LeanGeometry.Ilmanen1995.RegularZeroGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linarith

/-! # Comparing two cuts at a moving level

The collar and its width are fixed at a reference level. The actual level can
then vary, together with the perturbation of the defining function.
-/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {w δ : ℝ}
    {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] {J : ModelWithCorners ℝ F G}

/-- No points of the perturbed level can come from positive heights. Indeed,
the open positive part of the collar maps into the closed superlevel, while
each point of the perturbed level is approached from below on its fiber. -/
private theorem level_eq_of_sublevel
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f g : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t)
    (hd : ∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = δ → 0 < deriv (fun s ↦ g (C (x,s))) t)
    (hout : ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y ≠ δ)
    (e : Diffeomorph J J N N ∞)
    (hfix : ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), e y = y)
    (hmatch : ∀ y, g (e y) < δ ↔ f y < 0)
    {y : N} (hy : g (e y) = δ) : f y = 0 := by
  have hey : e y ∈ C '' (univ ×ˢ Ioo (-w) w) := by_contra fun h ↦ hout _ h hy
  have hmem : y ∈ C '' (univ ×ˢ Ioo (-w) w) := by
    by_contra h
    exact h (hfix y h ▸ hey)
  have hnonneg : 0 ≤ f y := le_of_not_gt fun h ↦ hy.not_lt ((hmatch y).mpr h)
  by_contra hne
  have hpos := hnonneg.lt_of_ne (Ne.symm hne)
  let U : Set (M × ℝ) := univ ×ˢ (Ioo (-w) w ∩ Ioi 0)
  have hU : IsOpen (C '' U) :=
    C.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (isOpen_univ.prod (isOpen_Ioo.inter isOpen_Ioi)) fun z hz ↦ hsource ⟨hz.1,hz.2.1⟩
  have hyU : y ∈ C '' U := by
    obtain ⟨⟨x,t⟩,ht,he⟩ := hmem
    rw [← he,hf x t ht.2] at hpos
    exact ⟨(x,t),⟨ht.1,ht.2,hpos⟩,he⟩
  obtain ⟨⟨x,t⟩,ht,he⟩ := hey
  have hc : ContinuousAt (fun s : ℝ ↦ e.symm (C (x,s))) t :=
    e.symm.continuous.continuousAt.comp
      ((C.contMDiffOn.continuousOn.continuousAt (C.open_source.mem_nhds (hsource ht))).comp
        (show ContinuousAt (fun s : ℝ ↦ (x,s)) t from
          (continuous_const.prodMk continuous_id).continuousAt))
  have hm : ∀ᶠ s : ℝ in 𝓝[<] t, e.symm (C (x,s)) ∈ C '' U :=
    (hc.eventually (hU.eventually_mem (by dsimp only; rw [he,e.symm_apply_apply]; exact hyU))).filter_mono
      nhdsWithin_le_nhds
  have hgt := (congrArg g he).trans hy
  have hp := hd x t ht.2 hgt
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt).1.eventually (lt_mem_nhds hp)
  obtain ⟨s,hm',hs',hst⟩ := (hm.and (hs.and self_mem_nhdsWithin)).exists
  have hlt : g (C (x,s)) < δ := by
    rw [← hgt]
    exact (slope_pos_iff_of_le (show s < t from hst).le).mp ((slope_comm (fun u ↦ g (C (x,u))) t s) ▸ hs')
  have hn := (hmatch (e.symm (C (x,s)))).mp (by rw [e.apply_symm_apply]; exact hlt)
  obtain ⟨⟨x',t'⟩,ht',he'⟩ := hm'
  rw [← he',hf x' t' ht'.2.1] at hn
  exact hn.not_ge (show 0 < t' from ht'.2.2).le

variable [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
    [T2Space N]

private theorem exists_moving_level_map
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t)
    (hgap : ∃ b > 0, ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), b ≤ |f y|) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = δ → 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ y, 2 * ε ≤ |f y| → |g y - f y| < ε) →
      ∃ e : Diffeomorph J J N N ∞,
        HasSupportedHomotopy e (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), e y = y ∧ e.symm y = y) ∧
        (∀ y, g (e y) < δ ↔ f y < 0) ∧ (∀ y, g (e y) = δ ↔ f y = 0) := by
  obtain ⟨a,ha,haw,h⟩ :=
    exists_supported_adjustment_of_deriv_pos_at_zero C hw hsource hf
  obtain ⟨b,hb,hgap⟩ := hgap
  let ε := min a b / 2
  have hε : 0 < ε := half_pos (lt_min ha hb)
  have hmin : 2 * ε = min a b := mul_div_cancel₀ _ two_ne_zero
  have hεa : 2 * ε ≤ a := hmin.trans_le (min_le_left _ _)
  have hεb : 2 * ε ≤ b := hmin.trans_le (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  intro δ hδ g hg hd herr
  have hsign (y : N) (hy : 2 * ε ≤ |f y|) :
      (g y - δ < 0 ↔ f y < 0) ∧ g y ≠ δ := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (herr y hy)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hδ
    rcases le_abs.mp hy with h | h
    · have hp : δ < g y := by linarith
      exact ⟨iff_of_false (by linarith) (by linarith),hp.ne'⟩
    · have hn : g y < δ := by linarith
      exact ⟨iff_of_true (by linarith) (by linarith),hn.ne⟩
  have ho (y) (hy : y ∉ C '' (univ ×ˢ Ioo (-w) w)) :=
    hsign y (hεb.trans (hgap y hy))
  let k (y : N) := g y - δ
  have hk (x) (t) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (k ∘ C) (x,t) :=
    (show ContDiffAt ℝ ∞ (fun u : ℝ ↦ u - δ) (g (C (x,t))) from
      contDiffAt_id.sub contDiffAt_const).contMDiffAt.comp_of_eq (hg x t ht) rfl
  have hdk (x) (t) (ht : t ∈ Ioo (-w) w) (hz : k (C (x,t)) = 0) :
      0 < deriv (fun s ↦ k (C (x,s))) t := by
    unfold k
    rw [deriv_sub_const]
    exact hd x t ht (sub_eq_zero.mp hz)
  have hends (x) : k (C (x,-a)) < 0 ∧ 0 < k (C (x,a)) := by
    have h₁ := hf x (-a) ⟨neg_lt_neg haw,(neg_lt_zero.mpr ha).trans hw⟩
    have h₂ := hf x a ⟨(neg_lt_zero.mpr hw).trans ha,haw⟩
    have hneg := hsign (C (x,-a)) (by rw [h₁,abs_neg,abs_of_pos ha]; exact hεa)
    have hpos := hsign (C (x,a)) (by rw [h₂,abs_of_pos ha]; exact hεa)
    refine ⟨hneg.1.mpr (by rw [h₁]; exact neg_lt_zero.mpr ha),?_⟩
    exact (le_of_not_gt fun h ↦ (h₂.trans_gt ha).not_gt (hpos.1.mp h)).lt_of_ne
      (Ne.symm (sub_ne_zero.mpr hpos.2))
  obtain ⟨e,hhom,hfix,hzero,hmatch,_⟩ := h k hk hdk hends (fun y hy ↦ (ho y hy).1)
  have hm (y) : g (e y) < δ ↔ f y < 0 := sub_neg.symm.trans (hmatch y)
  have hsub : univ ×ˢ Icc (-(w / 2)) (w / 2) ⊆ (univ : Set M) ×ˢ Ioo (-w) w :=
    prod_mono subset_rfl (Icc_subset_Ioo (neg_lt_neg (half_lt_self hw)) (half_lt_self hw))
  refine ⟨e,hhom,hfix,hm,fun y ↦ ⟨level_eq_of_sublevel C hsource hf hd (fun z hz ↦ (ho z hz).2)
    e (fun z hz ↦ (hfix z (fun h ↦ hz (image_mono hsub h))).1) hm,?_⟩⟩
  intro hy
  have hmem : y ∈ C '' (univ ×ˢ Ioo (-w) w) := by
    by_contra hn
    have hby := hgap y hn
    rw [hy,abs_zero] at hby
    exact hb.not_ge hby
  obtain ⟨⟨x,t⟩,ht,rfl⟩ := hmem
  rw [hf x t ht.2] at hy
  rw [hy]
  exact sub_eq_zero.mp (hzero x)

/-- A single collar at level zero compares all sufficiently close moving cuts.
The perturbation is only estimated away from the central strip. Inside the
collar, the vertical derivative is only tested on the actual moving level.
The diffeomorphism and its inverse fix the complement of the closed middle
half and match both strict sublevels and the levels themselves. -/
public theorem exists_supported_adjustment_moving_sublevels
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t)
    (hgap : ∃ b > 0, ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), b ≤ |f y|) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = δ → 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ y, 2 * ε ≤ |f y| → |g y - f y| < ε) →
      ∃ e : Diffeomorph J J N N ∞,
        HasSupportedHomotopy e (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), e y = y ∧ e.symm y = y) ∧
        (∀ y, g (e y) < δ ↔ f y < δ) ∧ (∀ y, f (e.symm y) < δ ↔ g y < δ) ∧
        (∀ y, g (e y) = δ ↔ f y = δ) ∧ (∀ y, f (e.symm y) = δ ↔ g y = δ) := by
  obtain ⟨ε,hε,h⟩ := exists_moving_level_map C hw hsource hf hgap
  refine ⟨ε,hε,?_⟩
  intro δ hδ g hg hd herr
  have hfc (x) (t) (ht : t ∈ Ioo (-w) w) :
      ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (f ∘ C) (x,t) := by
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)]
      with z hz using hf z.1 z.2 hz
  have hfd (x) (t) (ht : t ∈ Ioo (-w) w) : 0 < deriv (fun s ↦ f (C (x,s))) t := by
    have he : (fun s ↦ f (C (x,s))) =ᶠ[𝓝 t] id :=
      (isOpen_Ioo.eventually_mem ht).mono fun s hs ↦ hf x s hs
    rw [he.deriv_eq,deriv_id]
    exact one_pos
  obtain ⟨e₁,hhom₁,hfix₁,hlt₁,heq₁⟩ := h δ hδ f hfc (fun x t ht _ ↦ hfd x t ht)
    (fun _ _ ↦ by rw [sub_self,abs_zero]; exact hε)
  obtain ⟨e₂,hhom₂,hfix₂,hlt₂,heq₂⟩ := h δ hδ g hg hd herr
  let e := e₁.symm.trans e₂
  have hlt (y) : g (e y) < δ ↔ f y < δ := by
    simpa only [e,Diffeomorph.coe_trans,comp_apply,e₁.apply_symm_apply] using
      (hlt₂ (e₁.symm y)).trans (hlt₁ (e₁.symm y)).symm
  have heq (y) : g (e y) = δ ↔ f y = δ := by
    simpa only [e,Diffeomorph.coe_trans,comp_apply,e₁.apply_symm_apply] using
      (heq₂ (e₁.symm y)).trans (heq₁ (e₁.symm y)).symm
  refine ⟨e,hhom₂.comp hhom₁.symm,?_,hlt,?_,heq,?_⟩
  · intro y hy
    change e₂ (e₁.symm y) = y ∧ e₁ (e₂.symm y) = y
    rw [(hfix₁ y hy).2,(hfix₂ y hy).2]
    exact ⟨(hfix₂ y hy).1,(hfix₁ y hy).1⟩
  · intro y
    simpa only [e.apply_symm_apply] using (hlt (e.symm y)).symm
  · intro y
    simpa only [e.apply_symm_apply] using (heq (e.symm y)).symm
/-- Compare the moving strict cuts and the levels, forgetting the deformation. -/
public theorem exists_diffeomorph_matching_moving_sublevels
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t)
    (hgap : ∃ b > 0, ∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), b ≤ |f y|) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε → ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = δ → 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ y, 2 * ε ≤ |f y| → |g y - f y| < ε) →
      ∃ e : Diffeomorph J J N N ∞,
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), e y = y ∧ e.symm y = y) ∧
        (∀ y, g (e y) < δ ↔ f y < δ) ∧ (∀ y, f (e.symm y) < δ ↔ g y < δ) ∧
        (∀ y, g (e y) = δ ↔ f y = δ) ∧ (∀ y, f (e.symm y) = δ ↔ g y = δ) := by
  obtain ⟨ε,hε,h⟩ := exists_supported_adjustment_moving_sublevels C hw hsource hf hgap
  refine ⟨ε,hε,?_⟩
  intro δ hδ g hg hd herr
  obtain ⟨e,_,he⟩ := h δ hδ g hg hd herr
  exact ⟨e,he⟩

end LeanGeometry.Ilmanen1995
