module

public import LeanGeometry.Ilmanen1995.SmoothLevelGraph
import all LeanGeometry.Ilmanen1995.SmoothLevelGraph
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Matching a regular zero level in a collar

The derivative along a collar fiber need only be positive where the fiber meets
the zero level. In particular, derivative estimates are unnecessary on smooth
replacement disks whose images avoid that level.
-/

namespace LeanGeometry.Ilmanen1995

open Set Filter Function Topology
open scoped ContDiff Manifold

/-- Once a continuous function on an interval is nonnegative, it stays strictly
positive to the right if every zero is crossed with positive derivative. -/
private theorem pos_right_of_pos_deriv_at_zero {a b x y : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, f t = 0 → 0 < deriv f t)
    (hx : a < x) (hy : y < b) (hxy : x < y) (hfx : 0 ≤ f x) : 0 < f y := by
  have hsl (t) (ht : t ∈ Ioo a b) (hz : f t = 0) := by
    have hp := hd t ht hz
    exact hasDerivAt_iff_tendsto_slope_left_right.mp
      (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  obtain ⟨u,hu,huy,hfu⟩ : ∃ u, a < u ∧ u < y ∧ 0 < f u := by
    rcases hfx.eq_or_lt with he | hp
    · have hxt : x ∈ Ioo a b := ⟨hx,hxy.trans hy⟩
      have hs := (hsl x hxt he.symm).2.eventually (lt_mem_nhds (hd x hxt he.symm))
      obtain ⟨u,hpos,hu⟩ := (hs.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy))).exists
      exact ⟨u,hx.trans hu.1,hu.2,he.trans_lt ((slope_pos_iff_of_le hu.1.le).mp hpos)⟩
    · exact ⟨x,hx,hxy,hp⟩
  by_contra! hfy
  have hsub : Icc u y ⊆ Ioo a b := Icc_subset_Ioo hu hy
  have hcc := hc.mono hsub
  have hK : IsCompact (Icc u y ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset
      (hcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc' huy.le hcc (show 0 ∈ Icc (f y) (f u) from
    ⟨hfy,hfu.le⟩)
  obtain ⟨z,⟨hz,hfz⟩,hmin⟩ := hK.exists_isLeast ⟨t,ht,hft⟩
  change f z = 0 at hfz
  have huz : u < z := hz.1.lt_of_ne fun h ↦ hfu.ne' ((congrArg f h).trans hfz)
  have hs := (hsl z (hsub hz) hfz).1.eventually (lt_mem_nhds (hd z (hsub hz) hfz))
  obtain ⟨v,hpos,hv⟩ := (hs.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT huz))).exists
  have hfv : f v < 0 := by
    rw [← hfz]
    exact (slope_pos_iff_of_le hv.2.le).mp ((slope_comm f z v) ▸ hpos)
  have hvy := hv.2.le.trans hz.2
  obtain ⟨s,hs',hfs⟩ := intermediate_value_Icc' hv.1.le (hcc.mono (Icc_subset_Icc_right hvy))
    (show 0 ∈ Icc (f v) (f u) from ⟨hfv.le,hfu.le⟩)
  exact (hs'.2.trans_lt hv.2).not_ge (hmin ⟨⟨hs'.1,hs'.2.trans hvy⟩,hfs⟩)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [BoundarylessManifold I M]
    {g : M × ℝ → ℝ} {w ε : ℝ}

/-- Opposite signs at the two reference heights and a positive vertical derivative
at every zero suffice for a unique smooth graph of zeros in the strip. -/
public theorem exists_smoothLevelGraph_of_deriv_pos_at_zero (hε : 0 < ε) (hle : ε < w)
    (hg : ∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g (x,t))
    (hd : ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) = 0 → 0 < deriv (fun s ↦ g (x,s)) t)
    (hends : ∀ x, g (x,-ε) < 0 ∧ 0 < g (x,ε)) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x| < ε) ∧ (∀ x, g (x,u x) = 0) ∧
      ∀ x, ∀ t ∈ Ioo (-w) w, g (x,t) < 0 ↔ t < u x := by
  have hc (x : M) : ContinuousOn (fun t ↦ g (x,t)) (Ioo (-w) w) := fun t ht ↦
    ((hg x t ht).continuousAt.comp
      (show ContinuousAt (fun s : ℝ ↦ (x,s)) t from
        (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have hsub : Icc (-ε) ε ⊆ Ioo (-w) w := Icc_subset_Ioo (neg_lt_neg hle) hle
  have hroot (x : M) : ∃ t ∈ Ioo (-ε) ε, g (x,t) = 0 :=
    intermediate_value_Ioo (neg_le_self hε.le) ((hc x).mono hsub) (hends x)
  choose u hu hz using hroot
  have hu' (x) := hsub (Ioo_subset_Icc_self (hu x))
  have hlt (x) (t) (ht : t ∈ Ioo (-w) w) (h : t < u x) : g (x,t) < 0 := by
    by_contra! hn
    exact (hz x).not_gt
      (pos_right_of_pos_deriv_at_zero (hc x) (hd x) ht.1 (hu' x).2 h hn)
  have hgt (x) (t) (ht : t ∈ Ioo (-w) w) (h : u x < t) : 0 < g (x,t) :=
    pos_right_of_pos_deriv_at_zero (hc x) (hd x) (hu' x).1 ht.2 h (hz x).ge
  have hm (x) (t) (ht : t ∈ Ioo (-w) w) (h : g (x,t) = 0) : u x = t :=
    le_antisymm (le_of_not_gt fun h' ↦ h.not_lt (hlt x t ht h'))
      (le_of_not_gt fun h' ↦ h.not_gt (hgt x t ht h'))
  refine ⟨u,contMDiff_level_root hg hu' hz (fun x ↦ hd x _ (hu' x) (hz x)) hm,
    fun x ↦ abs_lt.mpr (hu x),hz,fun x t ht ↦ ⟨?_,hlt x t ht⟩⟩
  intro hn
  rcases lt_trichotomy t (u x) with h | h | h
  · exact h
  · exact False.elim (hn.ne (h ▸ hz x))
  · exact False.elim (hn.not_ge (hgt x t ht h).le)

variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
    [TopologicalSpace N] [ChartedSpace G N] [T2Space N] {J : ModelWithCorners ℝ F G}

/-- Match strict sublevels in an ambient collar when the vertical derivative is
positive only at the perturbed zero level. The two reference heights are chosen
before the perturbation, and the homotopy is supported in the middle half of the collar. -/
public theorem exists_supported_adjustment_of_deriv_pos_at_zero [CompactSpace M]
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ε < w ∧ ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = 0 → 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ x, g (C (x,-ε)) < 0 ∧ 0 < g (C (x,ε))) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ f y < 0) →
      ∃ Φ : Diffeomorph J J N N ∞,
        HasSupportedHomotopy Φ (C '' (univ ×ˢ Icc (-(w / 2)) (w / 2))) ∧
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x,0))) = 0) ∧
        (∀ y, g (Φ y) < 0 ↔ f y < 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ g y < 0) := by
  obtain ⟨ε,hε,hle,h⟩ := match_of_smoothLevelGraph C hw hsource hf
  refine ⟨ε,hε,hle,?_⟩
  intro g hg hd hends hout
  obtain ⟨u,hu,hsmall,hzero,hlevel⟩ :=
    exists_smoothLevelGraph_of_deriv_pos_at_zero hε hle hg hd hends
  exact h g u hu hsmall hzero hlevel hout
/-- Match the sublevels and discard the supported homotopy. -/
public theorem exists_diffeomorph_matching_sublevels_of_deriv_pos_at_zero [CompactSpace M]
    (C : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (M × ℝ) N ∞) (hw : 0 < w)
    (hsource : univ ×ˢ Ioo (-w) w ⊆ C.source) {f : N → ℝ}
    (hf : ∀ x, ∀ t ∈ Ioo (-w) w, f (C (x,t)) = t) :
    ∃ ε > 0, ε < w ∧ ∀ g : N → ℝ,
      (∀ x, ∀ t ∈ Ioo (-w) w, ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (g ∘ C) (x,t)) →
      (∀ x, ∀ t ∈ Ioo (-w) w, g (C (x,t)) = 0 → 0 < deriv (fun s ↦ g (C (x,s))) t) →
      (∀ x, g (C (x,-ε)) < 0 ∧ 0 < g (C (x,ε))) →
      (∀ y ∉ C '' (univ ×ˢ Ioo (-w) w), g y < 0 ↔ f y < 0) →
      ∃ Φ : Diffeomorph J J N N ∞,
        (∀ y ∉ C '' (univ ×ˢ Icc (-(w / 2)) (w / 2)), Φ y = y ∧ Φ.symm y = y) ∧
        (∀ x, g (Φ (C (x,0))) = 0) ∧
        (∀ y, g (Φ y) < 0 ↔ f y < 0) ∧ (∀ y, f (Φ.symm y) < 0 ↔ g y < 0) := by
  obtain ⟨ε,hε,hle,h⟩ := exists_supported_adjustment_of_deriv_pos_at_zero C hw hsource hf
  refine ⟨ε,hε,hle,?_⟩
  intro g hg hd hends hout
  obtain ⟨Φ,_,hΦ⟩ := h g hg hd hends hout
  exact ⟨Φ,hΦ⟩

end LeanGeometry.Ilmanen1995
