module

public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Quadratic cutoffs on a space with a proper exhaustion

A negative function value without any negative local minimum gives
contact points outside any prescribed compact sublevel. At such a point
a continuous upper support for the exhaustion produces a lower test
function for the original function. The argument uses no regularity
of distance near the center or at cut points.
-/

public section
namespace LeanGeometry

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {u r : X → ℝ}

/-- A negative value without a negative local minimum forces the
quadratic cutoff maxima to stay positive and leave every prescribed
sublevel as the cutoff scale tends to infinity. -/
theorem exists_quadratic_cutoff_max_of_not_isLocalMin
    (hu : Continuous u) (hr : Continuous r) (hr₀ : ∀ x, 0 ≤ r x)
    (hK : ∀ b, IsCompact {x | r x ≤ b}) (hneg : ∃ x, u x < 0)
    (hmin : ∀ x, u x < 0 → ¬ IsLocalMin u x) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ x,
      R < r x ∧ 0 < 1 - t * r x ∧ u x < 0 ∧ δ ≤ (1 - t * r x) ^ 2 * (-u x) ∧
      IsMaxOn (fun y ↦ (1 - t * r y) ^ 2 * (-u y)) {y | t * r y ≤ 1} x := by
  obtain ⟨z, hz⟩ := hneg
  obtain ⟨p, -, hp⟩ := (hK (max R (r z))).exists_isMinOn
    ⟨z, show r z ≤ max R (r z) from le_max_right _ _⟩ hu.continuousOn
  have hpn : u p < 0 := lt_of_le_of_lt (hp (show r z ≤ max R (r z) from le_max_right _ _)) hz
  obtain ⟨y, hy⟩ : ∃ y, u y < u p := by
    by_contra! h
    exact hmin p hpn (Eventually.of_forall h)
  let F := fun (t : ℝ) (x : X) ↦ (1 - t * r x) ^ 2 * (-u x)
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), -u p < F t y :=
    (show Continuous (fun t ↦ F t y) by unfold F; fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simpa [F] using neg_lt_neg hy))
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), t * r y < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp))
  refine ⟨-u p, neg_pos.mpr hpn, ?_⟩
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h₁' h₂' ht
  change 0 < t at ht
  have hK' : IsCompact {x | t * r x ≤ 1} := by
    simpa only [le_div_iff₀' ht] using hK (1 / t)
  obtain ⟨x, hx, hmax⟩ := hK'.exists_isMaxOn ⟨y, h₂'.le⟩
    (show Continuous (F t) by unfold F; fun_prop).continuousOn
  change t * r x ≤ 1 at hx
  have hFx : -u p < (1 - t * r x) ^ 2 * (-u x) := h₁'.trans_le (hmax h₂'.le)
  have hpos := lt_trans (neg_pos.mpr hpn) hFx
  have hun := neg_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))
  have hx' : 0 < 1 - t * r x := by
    by_contra! h
    rw [le_antisymm h (sub_nonneg.mpr hx), zero_pow (by decide), zero_mul] at hpos
    exact (lt_irrefl _ hpos)
  refine ⟨x, ?_, hx', hun, hFx.le, hmax⟩
  by_contra! h
  have hpx := hp (show r x ≤ max R (r z) from h.trans (le_max_left _ _))
  have hs : (1 - t * r x) ^ 2 ≤ 1 := by
    have h₀ := mul_nonneg ht.le (hr₀ x)
    nlinarith only [h₀, hx']
  exact (not_lt.mpr ((mul_le_of_le_one_left (neg_nonneg.mpr hun.le) hs).trans
    (neg_le_neg hpx))) hFx

/-- At a positive cutoff maximum the original function touches the
inverse square of every continuous upper support from above. -/
theorem isLocalMin_add_div_sq_of_cutoff_max {t : ℝ} (ht : 0 ≤ t) {x : X}
    (hx : 0 < 1 - t * r x) (hn : u x < 0)
    (hmax : IsMaxOn (fun y ↦ (1 - t * r y) ^ 2 * (-u y)) {y | t * r y ≤ 1} x)
    {ρ : X → ℝ} (hc : ContinuousAt ρ x) (he : ρ x = r x)
    (hs : ∀ᶠ y in 𝓝 x, r y ≤ ρ y) :
    IsLocalMin (fun y ↦ u y + ((1 - t * r x) ^ 2 * (-u x)) / (1 - t * ρ y) ^ 2) x := by
  have hp : ∀ᶠ y in 𝓝 x, 0 < 1 - t * ρ y :=
    (continuousAt_const.sub (continuousAt_const.mul hc)).eventually
      (lt_mem_nhds (by change 0 < 1 - t * ρ x; rwa [he]))
  filter_upwards [hs, hp] with y hy hty
  have hxy := sub_le_sub_left (mul_le_mul_of_nonneg_left hy ht) 1
  have hmax' : (1 - t * r y) ^ 2 * (-u y) ≤ (1 - t * r x) ^ 2 * (-u x) :=
    hmax (by change t * r y ≤ 1; linarith only [hxy, hty])
  have hdiv : -u y ≤ ((1 - t * r x) ^ 2 * (-u x)) / (1 - t * ρ y) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    rcases le_total 0 (-u y) with h | h
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hty.le hxy 2) h).trans hmax'
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans
        (mul_nonneg (sq_nonneg _) (neg_nonneg.mpr hn.le))
  change u x + _ ≤ u y + _
  rw [he, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne'), add_neg_cancel]
  linarith only [hdiv]

end LeanGeometry
