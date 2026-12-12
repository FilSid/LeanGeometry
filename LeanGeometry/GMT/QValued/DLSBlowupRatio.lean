module

public import LeanGeometry.GMT.QValued.DLSBlowupLower

/-! # Exact asymptotic energy ratios of blow-ups -/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {Ω : Opens (Source m)} {f g : Source m → Sym (Source n) Q}
  {a : Source m → Fin Q → Source n} {L : Source m → Fin Q → Source m →L[ℝ] Source n}
local notation "μΩ" => volume.restrict (Ω : Set (Source m))

variable {U : Opens (Source m)} {x c y : Source m} {r k s R : ℝ}
local notation "X" => Source m
local notation "μU" => volume.restrict (U : Set (Source m))

variable {α β : ℝ}
local notation "S" => sphere (0:X) 1
local notation "σ" => Measure.toSphere (volume : Measure X)

local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "𝓝₊" => 𝓝[>] (0:ℝ)

theorem dls_tendsto_mul_zero_pos (hs : 0 < s) :
    Tendsto (fun r : ℝ => r*s) 𝓝₊ 𝓝₊ := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using! ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds : 𝓝₊ ≤ 𝓝 (0:ℝ))).mul_const s
  filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hs

variable [NeZero m]

theorem dls_positive_frequency_limit
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0)
    (hβ : 0 < β) (hdec : DLSRadialInequality V f β)
    (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r) :
    ∃ α : ℝ, β ≤ α ∧ Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α) := by
  have hp (s : ℝ) (hs : s ∈ Ioo 0 R) :=
    dls_height_pos_of_energy isBounded_ball hmin hc Subset.rfl hs (hD s hs)
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hmin.sobolev
  have hmono := dls_ac_monotone (dls_frequency_ac isBounded_ball hmin hc Subset.rfl hp)
    ((dls_frequency_derivative isBounded_ball hmin hc hd hR Subset.rfl hp).mono fun _ h => h.2.1)
  have hl (s : ℝ) (hs : s ∈ Ioo 0 R) :=
    dls_frequency_lower_of_decay isBounded_ball hmin hc Subset.rfl hz hβ hdec hs (hD s hs)
  obtain ⟨a,_,_,ha⟩ := dls_limit_at_zero hR hmono fun s hs => hβ.le.trans (hl s hs)
  refine ⟨a,ge_of_tendsto ha ?_,ha⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs using hl s hs

private theorem small_ratio (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hs : 0 < s) (hs' : s ≤ 1) :
    Tendsto (fun r => dlsBallEnergy f x (r*s) / dlsBallEnergy f x r) 𝓝₊
      (𝓝 (s ^ ((m:ℝ)-2 + 2*α))) := by
  let I := dlsFrequency f x
  let D := dlsNormalizedEnergy f x
  have hp (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    dls_height_pos_of_energy isBounded_ball hmin hc Subset.rfl ht (hD t ht)
  have hpos (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 < D r :=
    div_pos (hD r hr) (pow_pos hr.1 _)
  have hb : ∀ᶠ r in 𝓝₊, I (r*s) / I r * s ^ (2*I r) ≤ D (r*s) / D r ∧
      D (r*s) / D r ≤ s ^ (2*I (r*s)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hI : 0 < I r := div_pos (mul_pos hr.1 (hD r hr)) (hp r hr)
    have h := (dls_corollary_3_18 hm isBounded_ball hmin hc Subset.rfl hp
      (mul_pos hr.1 hs) (mul_le_of_le_one_right hr.1.le hs') hr.2).2 hI
    rw [mul_div_cancel_left₀ s hr.1.ne'] at h
    exact ⟨(le_div_iff₀ (hpos r hr)).mpr h.1,(div_le_iff₀ (hpos r hr)).mpr h.2⟩
  have hi' := hi.comp (dls_tendsto_mul_zero_pos hs)
  have h₁ : Tendsto (fun r => I (r*s) / I r * s ^ (2*I r)) 𝓝₊ (𝓝 (s ^ (2*α))) := by
    simpa only [div_self ha.ne',one_mul] using!
      (hi'.div hi ha.ne').mul (tendsto_const_nhds.rpow (hi.const_mul 2) (Or.inl hs.ne'))
  have h₂ : Tendsto (fun r => s ^ (2*I (r*s))) 𝓝₊ (𝓝 (s ^ (2*α))) :=
    tendsto_const_nhds.rpow (hi'.const_mul 2) (Or.inl hs.ne')
  have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)
  rw [Real.rpow_add hs,← Nat.cast_ofNat (R := ℝ) (n := 2),
    ← Nat.cast_sub hm,Real.rpow_natCast,Nat.cast_ofNat]
  apply (h.const_mul (s^(m-2))).congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hr' := hr.1
  unfold D dlsNormalizedEnergy
  rw [mul_pow]
  field_simp


/-- A two-sided use of (3.44) gives convergence of the energy on every
fixed ball, stronger than the uniform bound needed for compactness. -/
theorem dls_energy_ratio_tendsto (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hs : 0 < s) :
    Tendsto (fun r => dlsBallEnergy f x (r*s) / dlsBallEnergy f x r) 𝓝₊
      (𝓝 (s ^ ((m:ℝ)-2 + 2*α))) := by
  rcases le_total s 1 with hs' | hs'
  · exact small_ratio hm hmin hc hR hD ha hi hs hs'
  have h := (small_ratio hm hmin hc hR hD ha hi (inv_pos.mpr hs)
    (inv_le_one_of_one_le₀ hs')).comp (dls_tendsto_mul_zero_pos hs)
  rw [Real.inv_rpow hs.le] at h
  simpa only [Function.comp_apply,mul_inv_cancel_right₀ hs.ne',inv_div,inv_inv] using!
    h.inv₀ (inv_ne_zero (Real.rpow_pos_of_pos hs _).ne')

theorem dlsBlowup_energy_tendsto (hm : 2 ≤ m)
    (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (ha : 0 < α) (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α))
    (hs : 0 < s) :
    Tendsto (fun r => dlsBallEnergy (dlsBlowup f x r) 0 s) 𝓝₊
      (𝓝 (s ^ ((m:ℝ)-2 + 2*α))) := by
  apply (dls_energy_ratio_tendsto hm hmin hc hR hD ha hi hs).congr'
  filter_upwards [Ioo_mem_nhdsGT hR,(dls_tendsto_mul_zero_pos hs).eventually
    (Ioo_mem_nhdsGT hR)] with r hr ht
  exact (dlsBlowup_energy hr.1 (hD r hr)
    (hmin.sobolev.mono (ball_subset_ball ht.2.le))).dlsBallEnergy_eq.symm

theorem dlsBlowup_frequency_tendsto (hmin : IsDirMinimizing V f)
    (hR : 0 < R) (hD : ∀ r ∈ Ioo 0 R, 0 < dlsBallEnergy f x r)
    (hi : Tendsto (dlsFrequency f x) 𝓝₊ (𝓝 α)) (hs : 0 < s) :
    Tendsto (fun r => dlsFrequency (dlsBlowup f x r) 0 s) 𝓝₊ (𝓝 α) := by
  apply (hi.comp (dls_tendsto_mul_zero_pos hs)).congr'
  filter_upwards [Ioo_mem_nhdsGT hR,(dls_tendsto_mul_zero_pos hs).eventually
    (Ioo_mem_nhdsGT hR)] with r hr ht
  exact (dlsBlowup_frequency hr.1 (hD r hr)
    (hmin.sobolev.mono (ball_subset_ball ht.2.le))).symm

end LeanGeometry.QValued
