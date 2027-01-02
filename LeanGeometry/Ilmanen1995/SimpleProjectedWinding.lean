module

public import LeanGeometry.Ilmanen1995.ImmersedSliceWinding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A simple monotone polar loop has exactly one turn

Ilmanen (1995), Lemma 12. If there were more than one turn, shifting
the lifted angle by one turn would give a continuous later point
strictly before the period. The difference in radii has a zero by
comparison at the extrema, giving a self-intersection.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

variable {z : ℝ → ℂ} {T : ℝ}

private theorem periodic_ne_inside_period (hT : 0 < T) (hp : Periodic z T)
    (hi : InjOn z (Ioc 0 T)) {x y : ℝ} (hxy : y ∈ Ioo x (x+T)) : z x ≠ z y := by
  intro he
  obtain ⟨m,hm,_⟩ := existsUnique_add_zsmul_mem_Ioc hT x 0
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ioc hT y 0
  rw [zero_add] at hm hn
  have heq := hi hm hn (((hp.zsmul m) x).trans (he.trans ((hp.zsmul n) y).symm))
  rw [zsmul_eq_mul,zsmul_eq_mul] at heq
  rcases le_or_gt m n with h | h
  · linarith only [heq,hxy.1,mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast h) hT.le]
  · have hn' : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith only [heq,hxy.2,mul_le_mul_of_nonneg_right hn' hT.le]

private theorem one_turn_intersection (hT : 0 < T) (hp : Periodic z T) (hz : Continuous z)
    (hi : InjOn z (Ioc 0 T)) {f : ℝ → ℝ} (hc : Continuous f) (hm : StrictMono f)
    (hstep : ∀ t, f t + 2 * Real.pi < f (t + T))
    (hray : ∀ t u, f u = f t + 2 * Real.pi → ‖z u‖ = ‖z t‖ → z t = z u) : False := by
  have hnext (t : ℝ) : ∃ u ∈ Icc t (t+T), f u = f t + 2 * Real.pi :=
    intermediate_value_Icc (le_add_of_nonneg_right hT.le) hc.continuousOn
      ⟨le_add_of_nonneg_right Real.two_pi_pos.le, (hstep t).le⟩
  choose u _ hu using hnext
  have huc : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have he : (f ∘ u) = fun x ↦ f x + 2 * Real.pi := funext hu
    have hfc : Continuous (f ∘ u) := he.symm ▸ hc.add continuous_const
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      exact (hfc.continuousAt.eventually (lt_mem_nhds (hm ha))).mono fun _ h ↦ hm.lt_iff_lt.mp h
    · intro a ha
      exact (hfc.continuousAt.eventually (gt_mem_nhds (hm ha))).mono fun _ h ↦ hm.lt_iff_lt.mp h
  have hne (t) : z t ≠ z (u t) := by
    apply periodic_ne_inside_period hT hp hi
    rw [mem_Ioo, ← hm.lt_iff_lt, ← hm.lt_iff_lt (a := u t), hu]
    exact ⟨lt_add_of_pos_right _ Real.two_pi_pos,hstep t⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hz.norm.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hz.norm.continuousOn
  obtain ⟨v,hv,hv'⟩ := hp.exists_mem_Ioc hT (u x) 0
  obtain ⟨w,hw,hw'⟩ := hp.exists_mem_Ioc hT (u y) 0
  rw [zero_add] at hv hw
  have hlo : ‖z x‖ ≤ ‖z (u x)‖ := by rw [hv']; exact hx (Ioc_subset_Icc_self hv)
  have hhi : ‖z (u y)‖ ≤ ‖z y‖ := by rw [hw']; exact hy (Ioc_subset_Icc_self hw)
  obtain ⟨t,ht⟩ := intermediate_value_univ₂ (a := x) (b := y)
    hz.norm (hz.norm.comp huc) hlo hhi
  exact hne t (hray t _ (hu t) ht.symm)

/-- Absolute winding on an injective projected slice with angular
velocity of constant sign. A half-open period distinguishes the seam. -/
public theorem IsSliceArgument.natAbs_eq_one_of_injOn {θ : ℝ → ℝ} {k : ℤ}
    (h : IsSliceArgument z T θ k) (hT : 0 < T) (hp : Periodic z T) (hz : Continuous z)
    (hm : StrictMono θ ∨ StrictAnti θ) (hi : InjOn z (Ioc 0 T)) : k.natAbs = 1 := by
  have hray (t u : ℝ) (he : θ u = θ t + 2 * Real.pi) (hn : ‖z u‖ = ‖z t‖) : z t = z u := by
    have he' : Complex.exp ((θ u : ℂ) * Complex.I) = Complex.exp ((θ t : ℂ) * Complex.I) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨1,?_⟩
      rw [he]
      push_cast
      ring
    exact (h.polar t).symm.trans (by rw [← he',← hn]; exact h.polar u)
  have hs := h.shift 0
  rw [zero_add] at hs
  rcases hm with hm | hm
  · have hk : 0 < k := by
      have h' : (0:ℝ) < k := pos_of_mul_pos_left (hs ▸ sub_pos.mpr (hm hT)) Real.two_pi_pos.le
      exact_mod_cast h'
    by_contra! hk'
    have hk2 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    refine one_turn_intersection hT hp hz hi h.regular.continuous hm ?_ hray
    intro t
    linarith only [h.shift t, mul_lt_mul_of_pos_right hk2 Real.two_pi_pos]
  · have hk : k < 0 := by
      have h' : (k:ℝ) < 0 := neg_of_mul_neg_left (hs ▸ sub_neg.mpr (hm hT)) Real.two_pi_pos.le
      exact_mod_cast h'
    by_contra! hk'
    have hk2 : (k:ℝ) < -1 := by exact_mod_cast (show k < -1 by omega)
    refine one_turn_intersection hT hp hz hi h.regular.continuous.neg
      (fun _ _ h' ↦ neg_lt_neg (hm h')) ?_ ?_
    · intro t
      simp only [Pi.neg_apply]
      linarith only [h.shift t,mul_lt_mul_of_pos_right hk2 Real.two_pi_pos]
    · intro t u he hn
      simp only [Pi.neg_apply] at he
      exact (hray u t (by linarith only [he]) hn.symm).symm

end LeanGeometry.Ilmanen1995
