module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanGeometry.Analysis.IntegralBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Backward contraction from symmetry of differentiated correlations

The test weight has compact support. Symmetry of the time derivative
then identifies the squared norm at time s with a pairing at times zero
and 2s. A uniform bound at negative times rules out backward growth.
-/

public section
namespace LeanGeometry.Kahler

open Set Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

private theorem backward_bound {P : ℝ → ℝ} (hb : BddAbove (P '' Iic 0))
    (h : ∀ t ≤ 0, 2 * P t ≤ P 0 + P (2 * t)) {s : ℝ} (hs : s ≤ 0) :
    P s ≤ P 0 := by
  let b := sSup (P '' Iic 0)
  have hp (t : ℝ) (ht : t ≤ 0) : P t ≤ b := le_csSup hb ⟨t, ht, rfl⟩
  have hc : b ≤ (P 0 + b) / 2 := by
    refine csSup_le ⟨P s, s, hs, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hx := hp (2 * t) (mul_nonpos_of_nonneg_of_nonpos zero_le_two ht)
    linarith only [h t ht, hx]
  linarith only [hp s hs, hc]

private theorem shifted_derivative {f g : ℝ → ℂ} {s t : ℝ} {p q : ℂ}
    (hf : HasDerivAt f p s) (hg : HasDerivAt g q (t - s)) (r : ℝ) :
    HasDerivAt (fun v ↦ r * (conj (f v) * g (t - v)).re)
      (r * (conj p * g (t - s) - conj (f s) * q).re) s := by
  have hh := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf
  have h := hh.mul (hg.comp_const_sub t s)
  rw [mul_neg, ← sub_eq_add_neg] at h
  exact (reCLM.hasFDerivAt.comp_hasDerivAt s h).const_mul r

private theorem cross_le (a b : ℂ) :
    2 * (conj a * b).re ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, mul_re, conj_re, conj_im]
  linarith only [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [T2Space X]

private theorem stationary {p q : ℝ → X → ℝ} {K : Set X} (hk : IsCompact K)
    (hp : Continuous (Function.uncurry p)) (hq : Continuous (Function.uncurry q))
    (hps : ∀ t x, x ∉ K → p t x = 0)
    (hqs : ∀ t x, x ∉ K → q t x = 0)
    (hd : ∀ t x, HasDerivAt (fun s ↦ p s x) (q t x) t)
    (hz : ∀ t, (∫ x, q t x ∂μ) = 0) (s : ℝ) :
    (∫ x, p s x ∂μ) = ∫ x, p 0 x ∂μ := by
  have h (t : ℝ) : HasDerivAt (fun v ↦ ∫ x, p v x ∂μ) 0 t := by
    have hp' (v : ℝ) : Continuous (p v) := hp.comp (continuous_const.prodMk continuous_id)
    have hq' : Continuous (q t) := hq.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := t - 1) (b := t + 1) |>.prod hk
      ).exists_bound_of_continuousOn hq.continuousOn
    have hI : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
      Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _)
    have hi : Integrable (p t) μ := by
      apply (hp' t).integrable_of_hasCompactSupport
      exact HasCompactSupport.of_support_subset_isCompact hk
        fun x hx ↦ by_contra fun hn ↦ hx (hps t x hn)
    rw [← hz t]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := p) (F' := q)
      hI (.of_forall fun v ↦ (hp' v).aestronglyMeasurable) hi hq'.aestronglyMeasurable
      ?_ (integrable_const |C|) (.of_forall fun x v _ ↦ hd v x)).2
    refine .of_forall fun x v hv ↦ ?_
    by_cases hx : x ∈ K
    · exact (hC (v,x) ⟨hv,hx⟩).trans (le_abs_self _)
    · rw [hqs v x hx, norm_zero]
      exact abs_nonneg _
  exact is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt) (fun t ↦ (h t).deriv) s 0


private theorem compact_contraction {A B : ℝ → X → ℂ}
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hd : ∀ t x, HasDerivAt (fun s ↦ A s x) (B t x) t)
    {χ : X → ℝ} (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hr : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hb : ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ tsupport χ, ‖A t x‖ ≤ C)
    (hz : ∀ s t, (∫ x, χ x * (conj (B s x) * A t x - conj (A s x) * B t x).re ∂μ) = 0)
    {s : ℝ} (hs : s ≤ 0) :
    (∫ x, χ x * ‖A s x‖ ^ 2 ∂μ) ≤ ∫ x, χ x * ‖A 0 x‖ ^ 2 ∂μ := by
  let P (t : ℝ) := ∫ x, χ x * ‖A t x‖ ^ 2 ∂μ
  have ha (t : ℝ) : Continuous (A t) := hA.comp (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) : Integrable (fun x ↦ χ x * ‖A t x‖ ^ 2) μ :=
    (hc.mul ((ha t).norm.pow 2)).integrable_of_hasCompactSupport hk.mul_right
  refine backward_bound (P := P) ?_ ?_ hs
  · obtain ⟨C, hC⟩ := hb
    refine ⟨∫ _ : X, C ^ 2 ∂μ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    refine integral_mono (hi t) (integrable_const _) fun x ↦ ?_
    by_cases hx : x ∈ tsupport χ
    · exact (mul_le_of_le_one_left (sq_nonneg _) (hr x).2).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hC t ht x hx) _)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
      exact sq_nonneg _
  intro t _
  let p (v : ℝ) (x : X) := χ x * (conj (A v x) * A (2 * t - v) x).re
  let q (v : ℝ) (x : X) := χ x *
    (conj (B v x) * A (2 * t - v) x - conj (A v x) * B (2 * t - v) x).re
  have hw : Continuous (fun z : ℝ × X ↦ (2 * t - z.1, z.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hp : Continuous (Function.uncurry p) := (hc.comp continuous_snd).mul
    (continuous_re.comp ((continuous_conj.comp hA).mul (hA.comp hw)))
  have hq : Continuous (Function.uncurry q) := (hc.comp continuous_snd).mul
    (continuous_re.comp (((continuous_conj.comp hB).mul (hA.comp hw)).sub
      ((continuous_conj.comp hA).mul (hB.comp hw))))
  have he := stationary (μ := μ) (p := p) (q := q) hk hp hq
    (fun _ x hx ↦ by simp only [p, image_eq_zero_of_notMem_tsupport hx, zero_mul])
    (fun _ x hx ↦ by simp only [q, image_eq_zero_of_notMem_tsupport hx, zero_mul])
    (fun v x ↦ shifted_derivative (hd v x) (hd (2 * t - v) x) _) (fun v ↦ hz v _) t
  have ht : P t = ∫ x, p 0 x ∂μ := by
    rw [← he]
    simp only [P, p, two_mul, add_sub_cancel_right, ← normSq_eq_conj_mul_self,
      ofReal_re, normSq_eq_norm_sq]
  have hj : Integrable (p 0) μ :=
    (hp.comp (continuous_const.prodMk continuous_id) : Continuous (p 0)
      ).integrable_of_hasCompactSupport hk.mul_right
  rw [ht, ← integral_const_mul]
  change _ ≤ (∫ x, χ x * ‖A 0 x‖ ^ 2 ∂μ) + ∫ x, χ x * ‖A (2 * t) x‖ ^ 2 ∂μ
  rw [← integral_add (hi 0) (hi _)]
  refine integral_mono (hj.const_mul _) ((hi 0).add (hi _)) fun x ↦ ?_
  simp only [p, sub_zero, ← mul_add, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (cross_le _ _) (hr x).1

/-- Compactly supported correlation identities and a local bound on
backward orbits imply global L² contraction at every negative time. -/
theorem integral_sq_le_of_symmetric_derivative {A B : ℝ → X → ℂ}
    (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
    (hd : ∀ t x, HasDerivAt (fun s ↦ A s x) (B t x) t)
    (ha : MemLp (A 0) 2 μ) (χ : ℕ → X → ℝ)
    (hc : ∀ j, Continuous (χ j)) (hk : ∀ j, HasCompactSupport (χ j))
    (hr : ∀ j x, χ j x ∈ Icc (0 : ℝ) 1) (hl : ∀ x, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hb : ∀ j, ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ tsupport (χ j), ‖A t x‖ ≤ C)
    (hz : ∀ j s t, (∫ x, χ j x *
      (conj (B s x) * A t x - conj (A s x) * B t x).re ∂μ) = 0)
    {s : ℝ} (hs : s ≤ 0) :
    MemLp (A s) 2 μ ∧ (∫ x, ‖A s x‖ ^ 2 ∂μ) ≤ ∫ x, ‖A 0 x‖ ^ 2 ∂μ := by
  have h (t : ℝ) : Continuous (A t) := hA.comp (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) (j : ℕ) : Integrable (fun x ↦ χ j x * ‖A t x‖ ^ 2) μ :=
    ((hc j).mul ((h t).norm.pow 2)).integrable_of_hasCompactSupport (hk j).mul_right
  rw [memLp_two_iff_integrable_sq_norm (h s).aestronglyMeasurable]
  refine integrable_of_tendsto_of_integral_le (hi s) (integrable_zero _ _ _) ?_ ?_ ?_
  · exact fun j ↦ ae_of_all _ fun x ↦ mul_nonneg (hr j x).1 (sq_nonneg _)
  · intro j
    refine (compact_contraction hA hB hd (hc j) (hk j) (hr j) (hb j) (hz j) hs).trans ?_
    have hi₀ := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
    refine integral_mono (hi 0 j) hi₀ fun x ↦ ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hr j x).2
  · exact ae_of_all _ fun x ↦ by simpa only [one_mul] using (hl x).mul_const (‖A s x‖ ^ 2)

end LeanGeometry.Kahler
