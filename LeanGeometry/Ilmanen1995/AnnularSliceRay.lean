module

public import LeanGeometry.Ilmanen1995.AnnularSliceWinding
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projected ray multiplicity of a regular spherical slice

Ilmanen (1995), Lemma 12, pp. 26–27. For a strictly monotone argument lift,
the absolute degree counts each ray, with multiplicity taken on the domain.
-/

namespace LeanGeometry.Ilmanen1995

open Set

private theorem ncard_int_levels_of_strictMono {f : ℝ → ℝ} {T : ℝ} {k : ℤ}
    (hT : 0 < T) (hc : Continuous f) (hm : StrictMono f) (hk : f T = f 0 + k) :
    {t ∈ Ioc 0 T | ∃ n : ℤ, f t = n}.ncard = k.natAbs := by
  have hk0 : 0 ≤ k := by
    have hp := hm hT
    rw [hk] at hp
    exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
  have hi : (Ioc ⌊f 0⌋ ⌊f T⌋).ncard = k.natAbs := by
    rw [← Finset.coe_Ioc, ncard_coe_finset, Int.card_Ioc, hk, Int.floor_add_intCast,
      add_sub_cancel_left]
    exact Int.ofNat_inj.mp ((Int.toNat_of_nonneg hk0).trans (Int.natAbs_of_nonneg hk0).symm)
  have he {t : ℝ} (ht : ∃ n : ℤ, f t = n) : f t = (⌊f t⌋ : ℝ) := by
    obtain ⟨n, hn⟩ := ht
    rw [hn, Int.floor_intCast]
  refine Eq.trans (ncard_congr (fun t _ ↦ ⌊f t⌋) ?_ ?_ ?_) hi
  · intro t ht
    exact ⟨Int.floor_lt.mpr ((he ht.2) ▸ hm ht.1.1),
      Int.le_floor.mpr ((he ht.2).symm.le.trans (hm.monotone ht.1.2))⟩
  · intro t u ht hu h
    exact hm.injective ((he ht.2).trans ((congrArg Int.cast h).trans (he hu.2).symm))
  · intro n hn
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ioc hT.le hc.continuousOn
      (show (n : ℝ) ∈ Ioc (f 0) (f T) from ⟨Int.floor_lt.mp hn.1, Int.le_floor.mp hn.2⟩)
    exact ⟨t, ⟨ht, n, heq⟩, by rw [heq, Int.floor_intCast]⟩

private theorem ncard_int_levels {f : ℝ → ℝ} {T : ℝ} {k : ℤ}
    (hT : 0 < T) (hc : Continuous f) (hm : StrictMono f ∨ StrictAnti f)
    (hk : f T = f 0 + k) :
    {t ∈ Ioc 0 T | ∃ n : ℤ, f t = n}.ncard = k.natAbs := by
  rcases hm with hm | hm
  · exact ncard_int_levels_of_strictMono hT hc hm hk
  have h := ncard_int_levels_of_strictMono (k := -k) hT hc.neg
    (fun _ _ h ↦ neg_lt_neg (hm h)) (by simp only [Pi.neg_apply, hk, Int.cast_neg, neg_add])
  have he : {t ∈ Ioc 0 T | ∃ n : ℤ, f t = n} =
      {t ∈ Ioc 0 T | ∃ n : ℤ, (-f) t = n} := by
    ext t
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by rw [Pi.neg_apply, hn, Int.cast_neg]⟩
    · rintro ⟨n, hn⟩
      exact ⟨-n, by rw [Int.cast_neg, ← hn, Pi.neg_apply, neg_neg]⟩
  rw [he, h, Int.natAbs_neg]

/-- The number of hits on any fixed projected ray over a period equals
the absolute winding. The half-open interval counts an endpoint once. -/
public theorem IsSliceArgument.ncard_ray {z : ℝ → ℂ} {T : ℝ} {θ : ℝ → ℝ} {k : ℤ}
    (h : IsSliceArgument z T θ k) (hT : 0 < T) (hm : StrictMono θ ∨ StrictAnti θ)
    (α : ℝ) :
    {t ∈ Ioc 0 T | (‖z t‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z t}.ncard =
      k.natAbs := by
  let f := fun t ↦ (θ t - α) / (2 * Real.pi)
  have hp := Real.two_pi_pos
  have he : {t ∈ Ioc 0 T | (‖z t‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = z t} =
      {t ∈ Ioc 0 T | ∃ n : ℤ, f t = n} := by
    ext t
    apply and_congr_right
    intro _
    have hn : (‖z t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (h.nonzero t))
    constructor
    · intro ht
      have ht' : Complex.exp ((θ t : ℂ) * Complex.I) =
          Complex.exp ((α : ℂ) * Complex.I) := by
        exact mul_left_cancel₀ hn ((h.polar t).trans ht.symm)
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp ht'
      have hi := congrArg Complex.im hn'
      simp at hi
      exact ⟨n, (div_eq_iff hp.ne').mpr (by linarith)⟩
    · rintro ⟨n, hn'⟩
      have hi : θ t = α + n * (2 * Real.pi) := by
        have := (div_eq_iff hp.ne').mp hn'
        linarith
      refine Eq.trans ?_ (h.polar t)
      congr 1
      symm
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨n, ?_⟩
      rw [hi]
      push_cast
      ring
  rw [he]
  refine ncard_int_levels hT ((h.regular.continuous.sub continuous_const).div_const _) ?_ ?_
  · exact hm.imp (fun hh _ _ ht ↦ div_lt_div_of_pos_right (sub_lt_sub_right (hh ht) _) hp)
      (fun hh _ _ ht ↦ div_lt_div_of_pos_right (sub_lt_sub_right (hh ht) _) hp)
  · have hs := h.shift 0
    rw [zero_add] at hs
    dsimp [f]
    rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff hp.ne']
    linarith

end LeanGeometry.Ilmanen1995
