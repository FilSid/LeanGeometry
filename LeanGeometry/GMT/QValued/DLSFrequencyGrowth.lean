module

public import LeanGeometry.GMT.QValued.DLSFrequency
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # DLS Corollary 3.18

Item (12) of the errata changes the right side of (3.42) to 2 I(s)/s.
The logarithmic comparison is proved also for intervals whose endpoint
has only one-sided continuity.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Set Metric Bornology
open scoped Topology ContDiff RealInnerProductSpace
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
  {x : Source m} {r R : ℝ}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))
local notation "X" => Source m
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

/-- DLS (3.42), height divided by the surface scaling factor. -/
@[expose] def dlsNormalizedHeight (f : Source m → Sym (Source n) Q) (x : X) (r : ℝ) : ℝ :=
  dlsHeight f x r / r^(m-1)

/-- DLS (3.44), energy at unit scale. Subtract in ℝ so that on the
line the normalized energy is the radius times the energy. -/
@[expose] def dlsNormalizedEnergy (f : Source m → Sym (Source n) Q) (x : X) (r : ℝ) : ℝ :=
  dlsBallEnergy f x r / r^((m:ℝ)-2)

theorem dls_normalized_energy_eq [NeZero m] (hr : 0 < r)
    (hp : 0 < dlsHeight f x r) :
    dlsNormalizedEnergy f x r = dlsFrequency f x r * dlsNormalizedHeight f x r := by
  unfold dlsNormalizedEnergy dlsFrequency dlsNormalizedHeight
  have hpow : r^(m-1) = r^((m:ℝ)-2) * r := by
    rw [← Real.rpow_natCast, Nat.cast_sub (NeZero.pos m), Nat.cast_one,
      show (m:ℝ)-1 = (m:ℝ)-2+1 by ring,Real.rpow_add hr,Real.rpow_one]
  rw [hpow]
  have hden := Real.rpow_pos_of_pos hr ((m:ℝ)-2)
  field_simp

/-- DLS (3.42) holds pointwise on the positive-height locus. -/
theorem dls_log_height_derivative [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hr : r ∈ Ioo 0 R) (hp : 0 < dlsHeight f x r) :
    HasDerivAt (fun s => Real.log (dlsNormalizedHeight f x s))
      (2 * dlsFrequency f x r / r) r := by
  have hd := dls_hasDerivAt_height hb hmin hcont hx hr
  have h := (hd.log hp.ne').sub (((hasDerivAt_id' r).log hr.1.ne').const_mul ((m-1:ℕ):ℝ))
  have h' := hr.1
  have he : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
    rw [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)),Nat.cast_one]
  have hval : (((m:ℝ)-1)/r*dlsHeight f x r + 2*dlsBallEnergy f x r) / dlsHeight f x r -
      ((m-1:ℕ):ℝ) * (1/r) = 2 * dlsFrequency f x r / r := by
    rw [he,dlsFrequency]
    field_simp
    ring
  rw [hval] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h',hd.continuousAt.eventually (lt_mem_nhds hp)] with s hs hs'
  simp only [dlsNormalizedHeight,Real.log_div (ne_of_gt hs') (pow_pos hs _).ne',
    Real.log_pow,Pi.sub_apply]

/-- Integrate the logarithmic derivative using monotonicity of the frequency. -/
theorem dls_log_growth {H I : ℝ → ℝ} {t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (hp : ∀ s ∈ Icc r t, 0 < H s)
    (hc : ContinuousOn H (Icc r t)) (hm : MonotoneOn I (Icc r t))
    (hd : ∀ s ∈ Ioo r t, HasDerivAt (fun z => Real.log (H z)) (2 * I s / s) s) :
    (r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t := by
  let F (c s : ℝ) := Real.log (H s) - 2*c*Real.log s
  have ht := hr.trans_le hrt
  have hrs := left_mem_Icc.mpr hrt
  have hts := right_mem_Icc.mpr hrt
  have hpos (s : ℝ) (hs : s ∈ Icc r t) := hr.trans_le hs.1
  have hC (c : ℝ) : ContinuousOn (F c) (Icc r t) :=
    (hc.log (fun s hs => (hp s hs).ne')).sub (continuousOn_const.mul
      (continuousOn_id.log (fun s hs => (hpos s hs).ne')))
  have hD (c : ℝ) (s : ℝ) (hs : s ∈ interior (Icc r t)) :
      HasDerivAt (F c) (2*(I s-c)/s) s := by
    rw [interior_Icc] at hs
    have h0 := hr.trans hs.1
    have h := (hd s hs).sub (((hasDerivAt_id' s).log h0.ne').const_mul (2*c))
    rw [show 2*(I s-c)/s = 2*I s/s - 2*c*(1/s) by ring]
    exact h
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc r t) (hC (I t))
    (fun s hs => (hD _ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hD _ s hs).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (sub_nonpos.mpr (hm (interior_subset hs) hts (interior_subset hs).2)))
        (hpos _ (interior_subset hs)).le) hrs hts hrt
  have hb := monotoneOn_of_deriv_nonneg (convex_Icc r t) (hC (I r))
    (fun s hs => (hD _ s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hD _ s hs).deriv]
      exact div_nonneg
        (mul_nonneg (by norm_num)
          (sub_nonneg.mpr (hm hrs (interior_subset hs) (interior_subset hs).1)))
        (hpos _ (interior_subset hs)).le) hrs hts hrt
  have hlog (c : ℝ) : Real.log ((r/t)^(2*c) * H t) =
      2*c*(Real.log r - Real.log t) + Real.log (H t) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hr ht) _).ne' (hp t hts).ne',
      Real.log_rpow (div_pos hr ht),Real.log_div hr.ne' ht.ne']
  have hmul (c : ℝ) := mul_pos (Real.rpow_pos_of_pos (div_pos hr ht) (2*c)) (hp t hts)
  constructor
  · rw [← Real.log_le_log_iff (hmul (I t)) (hp r hrs),hlog]
    unfold F at ha
    linarith
  · rw [← Real.log_le_log_iff (hp r hrs) (hmul (I r)),hlog]
    unfold F at hb
    linarith


private theorem energy_growth {D H I : ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hp : 0 ≤ H t) (hn : 0 ≤ I r)
    (hm : I r ≤ I t) (hi : 0 < I t) (er : D r = I r * H r) (et : D t = I t * H t)
    (h : (r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) :
    I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧ D r ≤ (r/t) ^ (2*I r) * D t := by
  rw [er,et]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.1 hn)
    field_simp
  · refine (mul_le_mul_of_nonneg_left h.2 hn).trans ?_
    rw [mul_left_comm (I r)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hp)
      (Real.rpow_pos_of_pos (div_pos hr ht) _).le

/-- The two height and energy comparisons (3.43) and (3.44) on every
closed subinterval of the positive-height region. -/
theorem dls_corollary_3_18 [NeZero m]
    (hb : IsBounded (Ω : Set X)) (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    {t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (htR : t < R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    ((r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) ∧
    (0 < I t → I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧
      D r ≤ (r/t) ^ (2*I r) * D t) := by
  intro H D I
  have ht := hr.trans_le hrt
  have hR := ht.trans htR
  have hs := Icc_subset_Ioo hr htR
  have hpos (s : ℝ) (h : s ∈ Icc r t) : 0 < H s :=
    div_pos (hp s (hs h)) (pow_pos (hs h).1 _)
  have hc : ContinuousOn H (Icc r t) :=
    ((dls_height_continuous (hcont.mono hx)).mono hs).div
      (continuousOn_id.pow _) (fun _ h => (pow_pos (hs h).1 _).ne')
  have hmono : MonotoneOn I (Ioo 0 R) := by
    obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
    exact dls_ac_monotone (dls_frequency_ac hb hmin hcont hx hp)
      ((dls_frequency_derivative hb hmin hcont hd hR hx hp).mono fun _ h => h.2.1)
  have h := dls_log_growth hr hrt hpos hc (hmono.mono hs)
    (fun s hu => dls_log_height_derivative hb hmin hcont hx (hs (Ioo_subset_Icc_self hu))
      (hp s (hs (Ioo_subset_Icc_self hu))))
  refine ⟨h,fun hi => energy_growth hr ht (hpos t (right_mem_Icc.mpr hrt)).le ?_
    (hmono ⟨hr,hrt.trans_lt htR⟩ ⟨ht,htR⟩ hrt) hi
    (dls_normalized_energy_eq hr (hp r ⟨hr,hrt.trans_lt htR⟩))
    (dls_normalized_energy_eq ht (hp t ⟨ht,htR⟩)) h⟩
  exact dls_frequency_nonneg (hmin.sobolev.mono
    ((ball_subset_ball (hrt.trans htR.le)).trans hx)) hr.le

end LeanGeometry.QValued
