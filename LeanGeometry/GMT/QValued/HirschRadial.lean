module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strictly contracting radial cutoff for the small-ball retraction

In De Lellis–Spadaro, arXiv:0803.0060v4, Lemma 3.7 (pp. 36–37), the output
radius has slope −1 on the taper. The authors’ erratum §2.1 (pp. 1–2)
uses a cutoff radius ρ > 2r. A wider taper gives slope of absolute value less
than one. The estimates hold in every real inner product space.
-/

public section
noncomputable section
namespace LeanGeometry.QValued

/-- For positive radius one, the original taper preserves the distance between the
two distinct points 5/4 and 7/4 on the positive ray. -/
theorem dls_original_annulus_isometry_counterexample :
    let θ := fun s : ℝ => ((2 - |s|) / |s|) * s
    let x : ℝ := 5/4
    let y : ℝ := 7/4
    1 < x ∧ x < y ∧ y < 2 ∧ dist (θ x) (θ y) = dist x y := by
  norm_num [Real.dist_eq]

/-- Radial displacement after retraction. For s above r, the slope is −k until zero. -/
def hirschTaper (r k s : ℝ) : ℝ := if s ≤ r then s else max 0 (r - k*(s-r))

theorem hirschTaper_bounds {r k s : ℝ} (hr : 0 < r) (hk : 0 < k) (hs : 0 ≤ s) :
    0 ≤ hirschTaper r k s ∧ hirschTaper r k s ≤ s ∧ hirschTaper r k s ≤ r := by
  unfold hirschTaper
  split_ifs with h
  · exact ⟨hs, le_rfl, h⟩
  · have hmul := mul_nonneg hk.le (sub_nonneg.mpr (le_of_not_ge h))
    exact ⟨le_max_left _ _, max_le hs (by linarith), max_le hr.le (by linarith)⟩

theorem hirschTaper_le_tail {r k L s : ℝ} (hk : 0 < k) (hL : r = k*(L-r)) (hs : s ≤ L) :
    hirschTaper r k s ≤ k*(L-s) := by
  unfold hirschTaper
  split_ifs with h
  · have hh := mul_nonneg hk.le (sub_nonneg.mpr h)
    nlinarith
  · apply max_le (mul_nonneg hk.le (sub_nonneg.mpr hs))
    linarith

theorem hirschTaper_zero {r k L s : ℝ} (hk : 0 < k) (hL : r = k*(L-r))
    (hrL : r < L) (hs : L ≤ s) : hirschTaper r k s = 0 := by
  rw [hirschTaper, ite_eq_right (hrL.trans_le hs).not_ge, max_eq_left]
  nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hs)]

open RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def factor (r k s : ℝ) : ℝ := if s = 0 then 1 else hirschTaper r k s / s

private theorem factor_spec {r k s : ℝ} (hr : 0 < r) (hk : 0 < k) (hs : 0 ≤ s) :
    0 ≤ factor r k s ∧ factor r k s ≤ 1 ∧ factor r k s * s = hirschTaper r k s := by
  obtain ⟨h₁,h₂,_⟩ := hirschTaper_bounds hr hk hs
  by_cases h : s = 0
  · simp [h, factor, hirschTaper, hr.le]
  · have hp : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    simp only [factor, ite_eq_right h]
    exact ⟨div_nonneg h₁ hs, (div_le_one hp).mpr h₂, div_mul_cancel₀ _ h⟩

/-- A radial cutoff of a vector, about the origin. -/
def hirschRadial (r k : ℝ) (x : V) : V := factor r k ‖x‖ • x

theorem hirschRadial_map (e : V ≃ₗᵢ[ℝ] V) (r k : ℝ) (x : V) :
    e (hirschRadial r k x) = hirschRadial r k (e x) := by
  simp [hirschRadial]

theorem hirschRadial_norm {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (x : V) :
    ‖hirschRadial r k x‖ = hirschTaper r k ‖x‖ := by
  obtain ⟨ha,_,he⟩ := factor_spec hr hk (norm_nonneg x)
  simpa [hirschRadial, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] using he

theorem hirschRadial_fixed {r k : ℝ} {x : V} (hx : ‖x‖ ≤ r) :
    hirschRadial r k x = x := by
  by_cases hz : ‖x‖ = 0 <;> simp [hirschRadial, factor, hz, hirschTaper, hx]

private theorem radial_sq {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (x y : V) :
    ‖hirschRadial r k x - hirschRadial r k y‖^2 =
      (hirschTaper r k ‖x‖ - hirschTaper r k ‖y‖)^2 +
      2*(factor r k ‖x‖*factor r k ‖y‖)*(‖x‖*‖y‖-⟪x,y⟫) := by
  obtain ⟨ha,_,hea⟩ := factor_spec hr hk (norm_nonneg x)
  obtain ⟨hb,_,heb⟩ := factor_spec hr hk (norm_nonneg y)
  rw [norm_sub_sq_real, hirschRadial_norm hr hk, hirschRadial_norm hr hk, ← hea, ← heb]
  simp only [hirschRadial, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem dist_sq_split (x y : V) :
    ‖x-y‖^2 = (‖x‖-‖y‖)^2 + 2*(‖x‖*‖y‖-⟪x,y⟫) := by
  rw [norm_sub_sq_real]; ring

private theorem taper_uniform {r k ε s t : ℝ} (hr : 0 < r) (hk : 0 < k)
    (he : 0 < ε) (hs : 0 ≤ s) (hst : s ≤ t) (ht : r+ε ≤ t) :
    |hirschTaper r k s-hirschTaper r k t| ≤ max k (r/(r+ε))*(t-s) := by
  let H := r/(r+ε)
  let M := max k H
  have hH : 0 < H := div_pos hr (by linarith)
  have hH' : H ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hHr : H*(r+ε) = r := div_mul_cancel₀ _ (by linarith)
  have hHt : r ≤ H*t := hHr ▸ mul_le_mul_of_nonneg_left ht hH.le
  have hkM : k*(t-s) ≤ M*(t-s) := mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)
  have hHM : H*(t-s) ≤ M*(t-s) := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hst)
  have hts : 0 ≤ M*(t-s) := (mul_nonneg hk.le (sub_nonneg.mpr hst)).trans hkM
  have htr : r < t := by linarith
  change _ ≤ M*(t-s)
  rw [hirschTaper, hirschTaper, ite_eq_right htr.not_ge, abs_le]
  by_cases hsr : s ≤ r
  · rw [ite_eq_left hsr]
    have ha := mul_le_mul_of_nonneg_right hH' hs
    have hb := mul_le_mul_of_nonneg_left (show t-r ≤ t-s by linarith) hk.le
    have hc := mul_nonneg hk.le (sub_nonneg.mpr htr.le)
    cases le_total 0 (r-k*(t-r)) with
    | inl hz => rw [max_eq_right hz]; constructor <;> linarith
    | inr hz => rw [max_eq_left hz]; constructor <;> linarith
  · rw [ite_eq_right hsr]
    have horder : r-k*(t-r) ≤ r-k*(s-r) := by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hst)]
    cases le_total 0 (r-k*(t-r)) with
    | inl hz => rw [max_eq_right hz,max_eq_right (hz.trans horder)]; constructor <;> linarith
    | inr hz =>
      rw [max_eq_left hz]
      cases le_total 0 (r-k*(s-r)) with
      | inl hs' => rw [max_eq_right hs']; constructor <;> linarith
      | inr hs' => rw [max_eq_left hs']; constructor <;> linarith

/-- Uniform contraction in Hilbert space away from the fixed ball. In particular
this permits equality of the input points and equality of the lower radial bound. -/
theorem hirschRadial_uniform {r k ε : ℝ} (hr : 0 < r) (hk : 0 < k) (hk' : k < 1)
    (he : 0 < ε) {x y : V} (hout : r+ε ≤ ‖x‖ ∨ r+ε ≤ ‖y‖) :
    dist (hirschRadial r k x) (hirschRadial r k y) ≤
      Real.sqrt (max k (r/(r+ε)))*dist x y := by
  wlog hxy : ‖x‖ ≤ ‖y‖ generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this hout.symm (le_of_not_ge hxy)
  let H := r/(r+ε)
  let M := max k H
  have hMt : 0 ≤ M := hk.le.trans (le_max_left _ _)
  have hH : H < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hM : M < 1 := max_lt hk' hH
  have ht : r+ε ≤ ‖y‖ := hout.elim (fun h => h.trans hxy) id
  have hHr : H*(r+ε) = r := div_mul_cancel₀ _ (by linarith)
  have hHt : r ≤ H*‖y‖ := hHr ▸ mul_le_mul_of_nonneg_left ht (by dsimp [H]; positivity)
  have ha := factor_spec hr hk (norm_nonneg x)
  have hb := factor_spec hr hk (norm_nonneg y)
  have hbH : factor r k ‖y‖ ≤ H := by
    apply le_of_mul_le_mul_right (a := ‖y‖)
    · rw [hb.2.2]; exact (hirschTaper_bounds hr hk (norm_nonneg y)).2.2.trans hHt
    · linarith
  have hprod : factor r k ‖x‖*factor r k ‖y‖ ≤ M := by
    calc _ ≤ 1*factor r k ‖y‖ := mul_le_mul_of_nonneg_right ha.2.1 hb.1
         _ ≤ M := by rw [one_mul]; exact hbH.trans (le_max_right k H)
  have htaper := taper_uniform hr hk he (norm_nonneg x) hxy ht
  have hsq : (hirschTaper r k ‖x‖-hirschTaper r k ‖y‖)^2 ≤ M*(‖x‖-‖y‖)^2 := by
    have hi : (hirschTaper r k ‖x‖-hirschTaper r k ‖y‖)^2 ≤ (M*(‖y‖-‖x‖))^2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hMt (sub_nonneg.mpr hxy))]; exact htaper)
    have hMi : M^2 ≤ M := by nlinarith [mul_nonneg hMt (sub_nonneg.mpr hM.le)]
    nlinarith only [hi,mul_le_mul_of_nonneg_right hMi (sq_nonneg (‖x‖-‖y‖))]
  have hsq' : ‖hirschRadial r k x-hirschRadial r k y‖^2 ≤ M*‖x-y‖^2 := by
    rw [radial_sq hr hk,dist_sq_split]
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr (real_inner_le_norm x y))]
  rw [dist_eq_norm,dist_eq_norm]
  have hval : (Real.sqrt M * ‖x-y‖)^2 = M*‖x-y‖^2 := by rw [mul_pow,Real.sq_sqrt hMt]
  change _ ≤ Real.sqrt M*‖x-y‖
  rw [← hval] at hsq'
  nlinarith only [hsq',mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg (x-y))]

/-- The taper on the middle annulus agrees with the formula in the official
DLS erratum, Section 2.1, including both interface radii. -/
theorem hirschRadial_erratum_annulus {r ρ : ℝ} (hr : 0 < r) (hρ : 2*r < ρ)
    (x : V) (hx : r ≤ ‖x‖) (hx' : ‖x‖ ≤ ρ) :
    hirschRadial r (r/(ρ-r)) x = ((ρ-‖x‖)/((ρ/r-1)*‖x‖)) • x := by
  let k := r/(ρ-r)
  have hk : 0 < k := div_pos hr (by linarith)
  have hrρ : ρ-r ≠ 0 := by linarith
  have hρ' : ρ/r-1 ≠ 0 := by
    have := (lt_div_iff₀ hr).mpr (by linarith : 1*r < ρ); linarith
  have hx0 : ‖x‖ ≠ 0 := by linarith
  have htail : r-k*(‖x‖-r)=k*(ρ-‖x‖) := by
    have he : k*(ρ-r) = r := div_mul_cancel₀ _ hrρ
    linarith
  have ht : hirschTaper r k ‖x‖ = k*(ρ-‖x‖) := by
    rw [hirschTaper]
    split_ifs with h
    · have he : ‖x‖ = r := le_antisymm h hx
      rw [he]; exact (div_mul_cancel₀ _ hrρ).symm
    · rw [htail,max_eq_right (mul_nonneg hk.le (sub_nonneg.mpr hx'))]
  change factor r k ‖x‖ • x = _
  rw [factor,ite_eq_right hx0,ht]
  congr 1
  dsimp [k]; field_simp

/-- Hilbert-space Lemma 2.1, equations (2) and (4) of the DLS erratum. -/
theorem dls_erratum_lemma_2_1 {r ρ : ℝ} (hr : 0 < r) (hρ : 2*r < ρ) :
    let Φ := hirschRadial (V := V) r (r/(ρ-r))
    (∀ x, ‖x‖ ≤ r → Φ x = x) ∧
    (∀ x, r ≤ ‖x‖ → ‖x‖ ≤ ρ → Φ x = ((ρ-‖x‖)/((ρ/r-1)*‖x‖)) • x) ∧
    (∀ x, ρ ≤ ‖x‖ → Φ x = 0) ∧
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x y, r+ε ≤ ‖x‖ → dist (Φ x) (Φ y) ≤ (1-δ)*dist x y := by
  let k := r/(ρ-r)
  have hk : 0 < k := div_pos hr (by linarith)
  have hk' : k < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hh : r = k*(ρ-r) := (div_mul_cancel₀ _ (by linarith)).symm
  refine ⟨fun _ hx => hirschRadial_fixed hx,fun x hx hx' => hirschRadial_erratum_annulus hr hρ x hx hx',?_,?_⟩
  · intro x hx
    apply norm_eq_zero.mp
    rw [hirschRadial_norm hr hk,hirschTaper_zero hk hh (by linarith) hx]
  · intro ε he
    have hH : r/(r+ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hm0 : 0 ≤ max k (r/(r+ε)) := hk.le.trans (le_max_left _ _)
    have hm : Real.sqrt (max k (r/(r+ε))) < 1 := by
      nlinarith [Real.sq_sqrt hm0,max_lt hk' hH]
    refine ⟨1-Real.sqrt (max k (r/(r+ε))),by linarith,?_⟩
    intro x y hx
    rw [sub_sub_cancel]
    exact hirschRadial_uniform hr hk hk' he (x := x) (y := y) (Or.inl hx)

end LeanGeometry.QValued
