module

public import LeanGeometry.GMT.QValued.DLSRateAsymptotics
import LeanGeometry.GMT.QValued.DLSFrequencyTrace
import LeanGeometry.GMT.QValued.DLSVariationIntegrable

/-! # The outer endpoint in Proposition 5.2 -/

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

/-- Extend the three power bounds to the trace circle, including frequency zero. -/
theorem dls_rate_to_trace [NeZero n] [NeZero Q] {C H₀ D₀ : ℝ}
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (ht : HasSobolevTrace V f f) (hH : 0 < H₀)
    (h : ∀ r ∈ Ioo 0 R, DLSRateBounds f x α γ C H₀ D₀ r) :
    ∀ r ∈ Ioc 0 R, DLSRateBounds f x α γ C H₀ D₀ r := by
  intro r hr
  rcases hr.2.eq_or_lt with rfl|hr'
  case inr => exact h r ⟨hr.1,hr'⟩
  have hp (s : ℝ) (hs : s ∈ Ioo 0 r) : 0 < dlsHeight f x s := by
    have h₁ := (h s hs).height.1
    have h₂ := lt_of_lt_of_le hH (sub_nonneg.mp h₁)
    rwa [lt_div_iff₀ (Real.rpow_pos_of_pos hs.1 _),zero_mul] at h₂
  have hi : Tendsto (dlsFrequency f x) (𝓝[<] r) (𝓝 (dlsFrequency f x r)) :=
    (dls_corollary_3_18_trace (d:=1) le_rfl hm hc ht hp
      (show r/2 ∈ Ioo 0 r from ⟨half_pos hR,half_lt_self hR⟩)).2.1
  have ht' : Tendsto id (𝓝[<] r) (𝓝 r) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := dls_height_trace_limit hR hm.sobolev hc ht
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels isBounded_ball hm.sobolev
  have hE := (dls_ball_energy_ac hm.sobolev hd hR.le (x:=x) Subset.rfl).1.continuousOn
  rw [uIcc_of_le hR.le] at hE
  have hleft : Tendsto id (𝓝[<] r) (𝓝[Icc 0 r] r) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht',?_⟩
    filter_upwards [Ioo_mem_nhdsLT hR] with z hZ using ⟨hZ.1.le,hZ.2.le⟩
  have he' : Tendsto (dlsBallEnergy f x) (𝓝[<] r) (𝓝 (dlsBallEnergy f x r)) :=
    (hE r ⟨hR.le,le_rfl⟩).tendsto.comp hleft
  have hb {u : ℝ → ℝ} {c : ℝ} (hu : Tendsto u (𝓝[<] r) (𝓝 (u r)))
      (hh : ∀ t ∈ Ioo 0 r, u t - c ∈ Icc (0:ℝ) (C*t^γ)) :
      u r - c ∈ Icc (0:ℝ) (C*r^γ) := by
    have hv := hu.sub_const c
    have hw := (ht'.rpow_const (p:=γ) (.inl hR.ne')).const_mul C
    have hmem : ∀ᶠ t in 𝓝[<] r, t ∈ Ioo 0 r := Ioo_mem_nhdsLT hR
    exact ⟨ge_of_tendsto hv (hmem.mono
      fun _ hs => (hh _ hs).1),
      le_of_tendsto_of_tendsto hv hw
        (hmem.mono fun _ hs => (hh _ hs).2)⟩
  exact ⟨hb hi (fun t hs => (h t hs).frequency),
    hb (u:=dlsRateHeight f x α) (hh.div (ht'.rpow_const (.inl hR.ne'))
      (Real.rpow_pos_of_pos hR _).ne') (fun t hs => (h t hs).height),
    hb (u:=dlsRateEnergy f x α) (he'.div (ht'.rpow_const (.inl hR.ne'))
      (Real.rpow_pos_of_pos hR _).ne') (fun t hs => (h t hs).energy)⟩

/-- The full interval 0 < r ≤ R, with the given boundary values interpreted
as the Sobolev trace. No continuity at the outer boundary is required. -/
theorem dls_proposition_5_2_up_to_trace [NeZero n] [NeZero Q]
    (hm : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hz : f x = Sym.replicate Q 0) (hD : 0 < D R)
    (ht : HasSobolevTrace V f f) :
    ∃ α > (0:ℝ), Tendsto I 𝓝₊ (𝓝 α) ∧
      ∃ γ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ > (0:ℝ), ∃ D₀ > (0:ℝ), D₀ = α*H₀ ∧
        ∀ r ∈ Ioc 0 R, DLSRateBounds f x α γ C H₀ D₀ r := by
  obtain ⟨α,ha,hl,γ,hγ,C,hC,H₀,hH,D₀,hD₀,he,h⟩ := dls_proposition_5_2 hm hc hR hz hD
  exact ⟨α,ha,hl,γ,hγ,C,hC,H₀,hH,D₀,hD₀,he,dls_rate_to_trace hm hc hR ht hH h⟩

end LeanGeometry.QValued
