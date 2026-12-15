module

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Vanishing normalized oscillations on shrinking parabolic time windows -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

private theorem antitone_limit_at_endpoint {T : ℝ} (hT : 0 < T) {Z : ℝ → ℝ}
    (hm : AntitoneOn Z (Ico 0 T)) (h₀ : ∀ s ∈ Ico 0 T, 0 ≤ Z s) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto Z (𝓝[<] T) (𝓝 d) := by
  let A := Z '' Ico 0 T
  have hA : A.Nonempty := ⟨Z 0,0,⟨le_rfl,hT⟩,rfl⟩
  have hlow : ∀ z ∈ A, 0 ≤ z := forall_mem_image.mpr h₀
  refine ⟨sInf A,le_csInf hA hlow,tendsto_order.2 ⟨fun a ha ↦ ?_,fun b hb ↦ ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact ha.trans_le (csInf_le ⟨0,hlow⟩ (mem_image_of_mem _ (Ioo_subset_Ico_self hs)))
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_csInf_lt hA hb
  filter_upwards [Ioo_mem_nhdsLT hu.2] with s hs
  exact (hm hu ⟨hu.1.trans hs.1.le,hs.2⟩ hs.1.le).trans_lt he

private theorem tendsto_of_controlled_drop {T D : ℝ} (hD : 0 ≤ D)
    {Z : ℝ → ℝ} {d : ℝ} (hlim : Tendsto Z (𝓝[<] T) (𝓝 d))
    {f : ℝ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        |f b - f a| ≤ c * (Z a - Z b) + ε * (D/(T-b)) * (b-a))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[<] T)) (hb : Tendsto b atTop (𝓝[<] T))
    {C : ℝ} (hc : 0 ≤ C) (hw : ∀ᶠ i in atTop,
      0 < a i ∧ a i ≤ b i ∧ b i - a i ≤ C * (T-b i)) :
    Tendsto (fun i ↦ f (b i) - f (a i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let ε := δ / (2 * (D*C + 1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨c,_,hc'⟩ := h ε he
  have hsmall : ε * (D*C) ≤ δ/2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq ?_
    unfold ε
    field_simp
  have hz : Tendsto (fun i ↦ c * (Z (a i) - Z (b i))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,Function.comp_apply] using ((hlim.comp ha).sub (hlim.comp hb)).const_mul c
  filter_upwards [hz.eventually_lt_const (half_pos hδ),hw,
    hb.eventually self_mem_nhdsWithin] with i hi hw' hb'
  have ht : 0 < T - b i := sub_pos.mpr hb'
  rw [Real.dist_eq,sub_zero]
  refine (hc' _ _ hw'.1 hw'.2.1 hb').trans_lt ?_
  have hle : ε * (D/(T-b i)) * (b i-a i) ≤ ε * (D*C) := by
    refine (mul_le_mul_of_nonneg_left hw'.2.2 (by positivity)).trans_eq ?_
    field_simp
  linarith only [hi,hsmall,hle]

private theorem tendsto_moving_time_left
    {T a b : ℝ} (hb : b < 0) {k t : ℕ → ℝ} (hp : ∀ j, 0 < k j)
    (hz : Tendsto k atTop (𝓝 0)) (hw : ∀ᶠ j in atTop, t j ∈ Icc a b) :
    Tendsto (fun j ↦ T + k j^2 * t j) atTop (𝓝[<] T) := by
  have hconst (v : ℝ) : Tendsto (fun j ↦ T + k j^2 * v) atTop (𝓝 T) := by
    simpa using ((hz.pow 2).mul_const v).const_add T
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (hconst a) (hconst b)
      (hw.mono fun j hj ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.1 (sq_nonneg _)))
      (hw.mono fun j hj ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.2 (sq_nonneg _)))) ?_
  filter_upwards [hw] with j hj
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_pos (hp j)) (hj.2.trans_lt hb))

private theorem tendsto_test_drop_parabolic {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    {Z : ℝ → ℝ} {d : ℝ} (hlim : Tendsto Z (𝓝[<] T) (𝓝 d))
    {f : ℝ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        |f b - f a| ≤ c * (Z a - Z b) + ε * (D/(T-b)) * (b-a))
    {u v : ℝ} (hv : v < 0) (huv : u ≤ v) {k t : ℕ → ℝ} (hp : ∀ j, 0 < k j)
    (hz : Tendsto k atTop (𝓝 0)) (hw : ∀ᶠ j in atTop, t j ∈ Icc u v) :
    Tendsto (fun j ↦ f (T+k j^2*t j) - f (T+k j^2*u)) atTop (𝓝 0) := by
  have ha := tendsto_moving_time_left (T := T) hv hp hz
    (.of_forall fun _ ↦ left_mem_Icc.mpr huv)
  have hc : 0 ≤ (v-u)/(-v) := div_nonneg (sub_nonneg.mpr huv) (neg_nonneg.mpr hv.le)
  refine tendsto_of_controlled_drop hD hlim h ha (tendsto_moving_time_left hv hp hz hw) hc ?_
  filter_upwards [hw,ha.eventually (Ioo_mem_nhdsLT hT)] with j hj ha'
  have hle := mul_le_mul_of_nonneg_left hj.2 (sq_nonneg (k j))
  refine ⟨ha'.1,add_le_add le_rfl (mul_le_mul_of_nonneg_left hj.1 (sq_nonneg _)),?_⟩
  refine le_trans (b := (v-u)/(-v) * (T - (T+k j^2*v))) ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (add_le_add le_rfl hle) _) hc)
  have he : (v-u)/(-v) * (T - (T+k j^2*v)) = k j^2*(v-u) := by
    field_simp [hv.ne]
    ring
  rw [he]
  linarith only [hle]

private theorem tendsto_signed_test_moving {T D : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    {Z : ℝ → ℝ} (hm : AntitoneOn Z (Ico 0 T)) (h₀ : ∀ s ∈ Ico 0 T, 0 ≤ Z s)
    {f : ℝ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
        |f b - f a| ≤ c * (Z a - Z b) + ε * (D/(T-b)) * (b-a))
    {u v : ℝ} (hv : v < 0) {k t r : ℕ → ℝ} (hp : ∀ j, 0 < k j)
    (hz : Tendsto k atTop (𝓝 0)) (ht : ∀ᶠ j in atTop, t j ∈ Icc u v)
    (hr : ∀ᶠ j in atTop, r j ∈ Icc u v) :
    Tendsto (fun j ↦ f (T+k j^2*t j) - f (T+k j^2*r j)) atTop (𝓝 0) := by
  obtain ⟨d,_,hl⟩ := antitone_limit_at_endpoint hT hm h₀
  obtain ⟨j,hj⟩ := ht.exists
  have huv := hj.1.trans hj.2
  simpa only [sub_sub_sub_cancel_right,sub_zero] using
    (tendsto_test_drop_parabolic hT hD hl h hv huv hp hz ht).sub
      (tendsto_test_drop_parabolic hT hD hl h hv huv hp hz hr)

end LeanGeometry.Ilmanen1995
