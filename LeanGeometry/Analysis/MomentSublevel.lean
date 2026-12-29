module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stability of compact moment sublevels

Sun–Zhang, *Kähler-Ricci shrinkers and Fano fibrations*, Lemma 3.3 (pp. 5–6).
Compress each segment from a minimizer into a fixed compact sublevel.
This also gives uniform two-sided control for jointly continuous families
of affine functions. No prescribed level has to be attained.
-/

public section
namespace LeanGeometry

open AffineMap Filter Set Topology

variable {P E : Type*} [TopologicalSpace P] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E] {L : P → E →ᵃ[ℝ] ℝ} {ξ : P}

private theorem eventually_abs_sub_lt_on_compact
    (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝 ξ, ∀ w ∈ K, |L η w - L ξ w| < δ := by
  have hU : IsOpen {q : P × E | |L q.1 q.2 - L ξ q.2| < δ} :=
    isOpen_lt (hL.sub (hL.comp (continuous_const.prodMk continuous_snd))).abs continuous_const
  have hsub : {ξ} ×ˢ K ⊆ {q : P × E | |L q.1 q.2 - L ξ q.2| < δ} := by
    rintro ⟨η, w⟩ ⟨hη, -⟩
    change η = ξ at hη
    simpa only [mem_ofPred_eq, hη, sub_self, abs_zero] using hδ
  obtain ⟨U, V, hUo, -, hξ, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hU hsub
  filter_upwards [hUo.mem_nhds (hξ (mem_singleton ξ))] with η hη w hw
  exact hUV (show (η, w) ∈ U ×ˢ V from ⟨hη, hV hw⟩)

/-- For affine functions on a convex set, proximity on a compact sublevel
gives arbitrarily small relative error everywhere after a fixed translation. -/
theorem exists_eventually_abs_sub_le_of_isCompact_sublevel
    {s : Set E} (hs : Convex ℝ s) (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    (hK : ∀ t : ℝ, IsCompact {w ∈ s | L ξ w ≤ t}) :
    ∃ m : ℝ, (∀ w ∈ s, m ≤ L ξ w) ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ η in 𝓝 ξ, ∀ w ∈ s, |L η w - L ξ w| ≤ ε * (L ξ w - m + 1) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨0, by simp only [mem_empty_iff_false, false_implies, implies_true],
      fun _ _ ↦ Eventually.of_forall fun _ _ hw ↦ False.elim hw⟩
  have hc : Continuous (L ξ) := hL.comp (continuous_const.prodMk continuous_id)
  obtain ⟨p, ⟨hp, hp₀⟩, hmin⟩ :=
    (hK (L ξ w₀)).exists_isMinOn ⟨w₀, hw₀, le_rfl⟩ hc.continuousOn
  have hlow : ∀ w ∈ s, L ξ p ≤ L ξ w := by
    intro w hw
    rcases le_total (L ξ w) (L ξ w₀) with h | h
    · exact hmin ⟨hw, h⟩
    · exact hp₀.trans h
  refine ⟨L ξ p, hlow, fun ε hε ↦ ?_⟩
  filter_upwards [eventually_abs_sub_lt_on_compact (ξ := ξ) hL (hK (L ξ p + 1))
    (half_pos hε)] with η hη w hw
  let d := L ξ w - L ξ p + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (sub_nonneg.mpr (hlow w hw))
  have hd₀ : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let z := lineMap p w d⁻¹
  have hz : z ∈ s := hs.lineMap_mem hp hw ⟨(inv_pos.mpr hd₀).le, inv_le_one_of_one_le₀ hd⟩
  have hz' : L ξ z ≤ L ξ p + 1 := by
    rw [show z = lineMap p w d⁻¹ from rfl, apply_lineMap, lineMap_apply_ring', add_comm]
    refine add_le_add_right ((inv_mul_le_iff₀ hd₀).mpr ?_) _
    rw [mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have h₁ := (hη z ⟨hz, hz'⟩).le
  have h₂ := (hη p ⟨hp, le_add_of_nonneg_right zero_le_one⟩).le
  have hdec : L η w - L ξ w = d * (L η z - L ξ z) - (d - 1) * (L η p - L ξ p) := by
    have hback : lineMap p z d = w := by
      rw [show z = lineMap p w d⁻¹ from rfl, lineMap_lineMap_right, mul_inv_cancel₀ hd₀.ne',
        lineMap_apply_one]
    calc
      _ = L η (lineMap p z d) - L ξ (lineMap p z d) := by rw [hback]
      _ = _ := by
        rw [(L η).apply_lineMap p z d, (L ξ).apply_lineMap p z d,
          lineMap_apply_ring, lineMap_apply_ring]
        ring
  rw [hdec]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hd₀, abs_of_nonneg (sub_nonneg.mpr hd)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hd₀.le)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hd))).trans ?_
  change d * (ε / 2) + (d - 1) * (ε / 2) ≤ ε * d
  linarith only [hε]

/-- Sun–Zhang's perturbation lemma for any continuous map with convex image.
A single lower bound works for all nearby parameters, and their sublevels
of any given height are all contained in one original compact sublevel. -/
theorem exists_eventually_isProperMap_of_convex_range
    {X : Type*} [TopologicalSpace X] {μ : X → E} (hμ : Continuous μ)
    (hs : Convex ℝ (range μ)) (hL : Continuous fun q : P × E ↦ L q.1 q.2)
    (hK : ∀ t : ℝ, IsCompact {x | L ξ (μ x) ≤ t}) :
    ∃ b : ℝ, ∀ᶠ η in 𝓝 ξ,
      (∀ x, (L ξ (μ x) + b) / 2 ≤ L η (μ x)) ∧
      (∀ x, b ≤ L η (μ x)) ∧
      (∀ t : ℝ, IsCompact {x | L η (μ x) ≤ t}) ∧
      IsProperMap (fun x ↦ L η (μ x)) := by
  have him : ∀ t : ℝ, IsCompact {w ∈ range μ | L ξ w ≤ t} := by
    intro t
    have heq : {w ∈ range μ | L ξ w ≤ t} = μ '' {x | L ξ (μ x) ≤ t} := by
      ext w
      constructor
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_range_self x, hx⟩
    rw [heq]
    exact (hK t).image hμ
  obtain ⟨m, hm, h⟩ := exists_eventually_abs_sub_le_of_isCompact_sublevel hs hL him
  refine ⟨m - 1, ?_⟩
  filter_upwards [h (1 / 2) (half_pos zero_lt_one)] with η hη
  have hlower (x : X) : (L ξ (μ x) + (m - 1)) / 2 ≤ L η (μ x) := by
    linarith only [(abs_sub_le_iff.mp (hη _ (mem_range_self x))).2]
  have hc : Continuous fun x ↦ L η (μ x) := hL.comp (continuous_const.prodMk hμ)
  have hcompact (t : ℝ) : IsCompact {x | L η (μ x) ≤ t} := by
    refine (hK (2 * t - (m - 1))).of_isClosed_subset (isClosed_le hc continuous_const) ?_
    intro x hx
    change L η (μ x) ≤ t at hx
    change L ξ (μ x) ≤ 2 * t - (m - 1)
    linarith only [hlower x, hx]
  refine ⟨hlower, fun x ↦ ?_, hcompact, isProperMap_iff_isCompact_preimage.mpr ⟨hc, ?_⟩⟩
  · linarith only [hlower x, hm _ (mem_range_self x)]
  · intro K hK'
    obtain ⟨B, hB⟩ := hK'.bddAbove
    exact (hcompact B).of_isClosed_subset (hK'.isClosed.preimage hc) fun _ hx ↦ hB hx

end LeanGeometry
