module

public import LeanGeometry.GMT.QValued.DLSRateComparison

/-! # Scalar integration of the gap and normalized-height inequalities -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Metric Filter Set Bornology
open scoped Topology
attribute [local instance] matchingMetric

local notation "𝓛" => (2 * Real.pi)
local notation "𝓘" => (Icc 0 (2 * Real.pi))
local notation "𝔹" => (ball (0:Source 2) 1)
local notation "𝒟" => (dlsUnitBall (Source 2))
local notation "X" => Source 2
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

variable {n Q : ℕ} {α γ R r : ℝ} {x : X} {f g : X → Sym (Source n) Q}
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "D" => dlsBallEnergy f x
local notation "H" => dlsHeight f x
local notation "I" => dlsFrequency f x

variable {F M : ℝ → ℝ} {K : ℝ}

/-- Integrate (5.11) using local absolute continuity, without assuming
absolute continuity of the frequency at either endpoint. -/
theorem dls_rate_scalar (hR : 0 < R) (hγ : 0 < γ)
    (ha : ∀ s ∈ Ioo 0 R, ∀ t ∈ Ioo 0 R, AbsolutelyContinuousOnInterval F s t)
    (hl : Tendsto F 𝓝₊ (𝓝 α)) (hn : ∀ t ∈ Ioo 0 R, α ≤ F t)
    (hK : ∀ t ∈ Ioo 0 R, F t ≤ K)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 R),
      DifferentiableAt ℝ F t ∧ (2/t)*(α+γ-F t)*(F t-α) ≤ deriv F t) :
    ∃ C > (0:ℝ), ∀ t ∈ Ioo 0 R, F t - α ≤ C * t ^ γ := by
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hl.eventually (gt_mem_nhds (show α < α + γ/2 by linarith)) |>.and
      (Ioo_mem_nhdsGT hR : ∀ᶠ t in 𝓝₊, t ∈ Ioo 0 R))
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hs
  have hρR := (hs' (show ρ ∈ Ioo (0:ℝ) s from ⟨hρ,hρ'⟩)).2
  have hργ := Real.rpow_pos_of_pos hρ γ
  refine ⟨(K-α+1)/ρ^γ,div_pos (by linarith [hK _ hρR,hn _ hρR]) hργ,fun t ht => ?_⟩
  rcases le_total t ρ with htρ|htρ
  · have hpow : ContDiffOn ℝ 1 (fun t : ℝ => t ^ (-γ)) (uIcc t ρ) := by
      rw [uIcc_of_le htρ]
      exact contDiffOn_id.rpow_const_of_ne fun y hy => (ht.1.trans_le hy.1).ne'
    have hmon : t^(-γ) * (F t - α) ≤ ρ^(-γ) * (F ρ - α) := by
      have hsub : Ioo t ρ ⊆ Ioo 0 R := Ioo_subset_Ioo ht.1.le hρR.2.le
      apply dls_ac_le htρ (hpow.absolutelyContinuousOnInterval.mul
        ((ha _ ht _ hρR).sub (contDiff_const (c:=α)).contDiffOn.absolutelyContinuousOnInterval))
      filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae_restrict_of_subset hsub hd]
        with y hy hf
      have hy₀ := ht.1.trans hy.1
      have hv : F y < α + γ/2 := (hs' ⟨hy₀,hy.2.trans hρ'⟩).1
      have hp := Real.hasDerivAt_rpow_const (p:=-γ) (Or.inl hy₀.ne')
      have hD : γ * (F y - α) ≤ y * deriv F y := by
        have h := mul_le_mul_of_nonneg_left hf.2 hy₀.le
        rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hy₀.ne'] at h
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith)
          (sub_nonneg.mpr (hn y (hsub hy)))) h
      change 0 ≤ deriv ((fun t : ℝ => t ^ (-γ)) * (fun t => F t - α)) y
      rw [(hp.mul (hf.1.hasDerivAt.sub_const α)).deriv]
      rw [show y^(-γ) = y^(-γ - 1) * y by rw [← Real.rpow_add_one hy₀.ne',sub_add_cancel]]
      convert mul_nonneg (Real.rpow_nonneg hy₀.le (-γ-1)) (sub_nonneg.mpr hD) using 1
      ring
    rw [Real.rpow_neg ht.1.le,Real.rpow_neg hρ.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht.1 _),
      ← div_eq_inv_mul,mul_comm] at hmon
    exact hmon.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [hK _ hρR]) hργ.le)
      (Real.rpow_nonneg ht.1.le _))
  · have hh := Real.rpow_le_rpow hρ.le htρ hγ.le
    have hpos : 0 < K-α+1 := by linarith [hK _ ht,hn _ ht]
    exact le_trans (by linarith [hK _ ht] : F t - α ≤ (K-α+1))
      ((div_mul_cancel₀ _ hργ.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hh (div_pos hpos hργ).le))


theorem dls_rate_height_mono
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt M ((2/t)*(F t-α)*M t) t)
    (hn : ∀ t ∈ Ioo 0 R, α ≤ F t) (hp : ∀ t ∈ Ioo 0 R, 0 < M t) :
    MonotoneOn M (Ioo 0 R) := by
  have h (t) (ht : t ∈ Ioo 0 R) := (hd t ht).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 R)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).differentiableWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  rw [(hd t ht').deriv]
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) ht'.1.le)
    (sub_nonneg.mpr (hn t ht'))) (hp t ht').le

/-- For fixed r use M(t) ≤ M(r) in the derivative inequality and subtract
a power. This avoids exponentiating the normalized height. -/
private theorem height_bound {C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt M ((2/t)*(F t-α)*M t) t)
    (hm : MonotoneOn M (Ioo 0 R)) (hp : ∀ t ∈ Ioo 0 R, 0 < M t)
    (hf : ∀ t ∈ Ioo 0 R, F t - α ≤ C*t^γ)
    (hr : r ∈ Ioo 0 R) {s : ℝ} (hs : s ∈ Ioo 0 r) :
    M r - M s ≤ (2*C/γ)*M r*(r^γ) := by
  let A := (2*C/γ)*M r
  have hA : 0 < A := mul_pos (by positivity) (hp _ hr)
  let w (t : ℝ) := M t - A*t^γ
  have hsub : Icc s r ⊆ Ioo 0 R := Icc_subset_Ioo hs.1 hr.2
  have h (t : ℝ) (ht : t ∈ Icc s r) :
      HasDerivAt w ((2/t)*(F t-α)*M t - A*(γ*t^(γ-1))) t :=
    (hd t (hsub ht)).sub ((Real.hasDerivAt_rpow_const (p:=γ)
      (Or.inl (hsub ht).1.ne')).const_mul A)
  have hw : AntitoneOn w (Icc s r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s r)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have hv := hsub ht'
    have h₀ := hv.1
    rw [(h t ht').deriv,sub_nonpos]
    calc
      _ ≤ 2/t*(C*t^γ)*M r :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hf _ hv) (by positivity : 0 ≤ 2/t)) (hp _ hv).le).trans
        (mul_le_mul_of_nonneg_left (hm hv hr ht'.2) (by positivity))
      _ = _ := by
        unfold A
        rw [Real.rpow_sub_one h₀.ne']
        field_simp
  have he := hw (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2.le
  unfold w at he
  change _ ≤ A * r^γ
  linarith [mul_pos hA (Real.rpow_pos_of_pos hs.1 γ)]

/-- Quantitative convergence of normalized height, with a strictly positive limit. -/
theorem dls_rate_height_scalar {C : ℝ} (hR : 0 < R) (hγ : 0 < γ) (hC : 0 < C)
    (hd : ∀ t ∈ Ioo 0 R, HasDerivAt M ((2/t)*(F t-α)*M t) t)
    (hm : MonotoneOn M (Ioo 0 R)) (hp : ∀ t ∈ Ioo 0 R, 0 < M t)
    (hf : ∀ t ∈ Ioo 0 R, F t - α ≤ C*t^γ) :
    ∃ H₀ > (0:ℝ), ∀ t ∈ Ioo 0 R, 0 ≤ M t - H₀ ∧ M t - H₀ ≤ (2*C/γ)*M t*t^γ := by
  obtain ⟨L,hL,hb,hl⟩ := dls_limit_at_zero hR hm (fun t ht => (hp t ht).le)
  have h (t : ℝ) (ht : t ∈ Ioo 0 R) : M t-L ≤ (2*C/γ)*M t*t^γ := by
    refine le_of_tendsto (tendsto_const_nhds.sub hl) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact height_bound hγ hC hd hm hp hf ht hs
  refine ⟨L,hL.lt_of_ne ?_,fun t ht => ⟨sub_nonneg.mpr (hb t ht),h t ht⟩⟩
  intro he
  have ht : Tendsto (fun t : ℝ => t^γ) 𝓝₊ (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using
      ((Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).continuousWithinAt (s:=Ioi 0)).tendsto
  have ht' : Tendsto (fun t : ℝ => (2*C/γ)*t^γ) 𝓝₊ (𝓝 0) := by simpa using ht.const_mul (2*C/γ)
  obtain ⟨t,h₁,h₂⟩ := ((ht'.eventually (gt_mem_nhds zero_lt_one)).and (Ioo_mem_nhdsGT hR)).exists
  have h₃ := h t h₂
  rw [← he,sub_zero,mul_right_comm] at h₃
  exact (mul_lt_of_lt_one_left (hp _ h₂) h₁).not_ge h₃

end LeanGeometry.QValued
