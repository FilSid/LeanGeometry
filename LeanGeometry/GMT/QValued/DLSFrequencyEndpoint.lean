module

public import LeanGeometry.GMT.QValued.DLSBlowupLower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # DLS Corollary 3.18 up to the outer radius -/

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

/-- Up to the outer sphere, the height is computed using the continuous
representative on the closed ball. The energy needs no endpoint convention. -/
theorem dls_corollary_3_18_endpoint [NeZero m]
    (hb : IsBounded (Ω : Set X)) (hmin : IsDirMinimizing Ω f)
    (hcont : ContinuousOn f Ω) (hx : ball x R ⊆ (Ω : Set X))
    (hc : ContinuousOn f (closedBall x R))
    (hp : ∀ s ∈ Ioc 0 R, 0 < dlsHeight f x s)
    {t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (htR : t ≤ R) :
    let H := dlsNormalizedHeight f x
    let D := dlsNormalizedEnergy f x
    let I := dlsFrequency f x
    ((r/t) ^ (2*I t) * H t ≤ H r ∧ H r ≤ (r/t) ^ (2*I r) * H t) ∧
    (0 < I t → I r / I t * (r/t) ^ (2*I t) * D t ≤ D r ∧
      D r ≤ (r/t) ^ (2*I r) * D t) := by
  intro H D I
  have ht := hr.trans_le hrt
  rcases hrt.eq_or_lt with he | hrt
  · subst t
    rw [div_self hr.ne',Real.one_rpow,one_mul]
    exact ⟨⟨le_rfl,le_rfl⟩,fun h => by simp [h.ne']⟩
  have hR := ht.trans_le htR
  obtain ⟨_,_,_,_,hd⟩ := dls_memLp_derivative_labels hb hmin.sobolev
  have hD := (dls_ball_energy_ac hmin.sobolev hd hR.le hx).1.continuousOn
  rw [uIcc_of_le hR.le] at hD
  have hH : ContinuousOn (dlsHeight f x) (Icc 0 R) :=
    (continuousOn_id.pow (m-1)).mul (dlsSphereMeanSq_continuous hc)
  have hleft : Tendsto id (𝓝[<] t) (𝓝[Icc 0 R] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht] with z hz using ⟨hz.1.le,hz.2.le.trans htR⟩
  have ht' : t ∈ Icc 0 R := ⟨ht.le,htR⟩
  have ht₀ : Tendsto id (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hd' : Tendsto (dlsBallEnergy f x) (𝓝[<] t) (𝓝 (dlsBallEnergy f x t)) :=
    (hD t ht').tendsto.comp hleft
  have hh' : Tendsto (dlsHeight f x) (𝓝[<] t) (𝓝 (dlsHeight f x t)) :=
    (hH t ht').tendsto.comp hleft
  have hI : Tendsto I (𝓝[<] t) (𝓝 (I t)) :=
    (ht₀.mul hd').div hh' (hp _ ⟨ht,htR⟩).ne'
  have hh : Tendsto H (𝓝[<] t) (𝓝 (H t)) :=
    hh'.div (ht₀.pow _) (pow_pos ht _).ne'
  have hd'' : Tendsto D (𝓝[<] t) (𝓝 (D t)) :=
    hd'.div (ht₀.rpow_const (.inl ht.ne')) (Real.rpow_pos_of_pos ht _).ne'
  have hbase : Tendsto (fun z => r / z) (𝓝[<] t) (𝓝 (r/t)) :=
    tendsto_const_nhds.div ht₀ ht.ne'
  have hlo := hbase.rpow (hI.const_mul 2) (Or.inl (div_pos hr ht).ne')
  have hup := hbase.rpow_const (p := 2*I r) (Or.inl (div_pos hr ht).ne')
  have he : ∀ᶠ z in 𝓝[<] t,
      ((r/z) ^ (2*I z) * H z ≤ H r ∧ H r ≤ (r/z) ^ (2*I r) * H z) ∧
      (0 < I z → I r / I z * (r/z) ^ (2*I z) * D z ≤ D r ∧
        D r ≤ (r/z) ^ (2*I r) * D z) := by
    filter_upwards [Ioo_mem_nhdsLT hrt] with z hz using
      dls_corollary_3_18 hb hmin hcont hx (fun a ha => hp a ⟨ha.1,ha.2.le⟩)
        hr hz.1.le (hz.2.trans_le htR)
  refine ⟨⟨le_of_tendsto (hlo.mul hh) (he.mono fun _ h => h.1.1),
    ge_of_tendsto (hup.mul hh) (he.mono fun _ h => h.1.2)⟩,fun hi => ?_⟩
  have h := (he.and (hI.eventually (lt_mem_nhds hi))).mono fun _ h => h.1.2 h.2
  exact ⟨le_of_tendsto (((tendsto_const_nhds.div hI hi.ne').mul hlo).mul hd'')
    (h.mono fun _ he => he.1),ge_of_tendsto (hup.mul hd'') (h.mono fun _ he => he.2)⟩


/-- DLS (3.42), with the variable s on the right as in the errata,
including closed intervals ending at the outer radius. -/
theorem dls_formula_3_42 [NeZero m] (hb : IsBounded (Ω : Set X))
    (hmin : IsDirMinimizing Ω f) (hcont : ContinuousOn f Ω)
    (hx : ball x R ⊆ (Ω : Set X)) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    {t : ℝ} (hr : 0 < r) (htR : t ≤ R) :
    ∀ᵐ s ∂volume.restrict (Icc r t),
      HasDerivAt (fun z => Real.log (dlsNormalizedHeight f x z)) (2*dlsFrequency f x s / s) s := by
  have h : ∀ᵐ s : ℝ ∂volume, s ≠ R := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h] with s hs hs'
  have hu : s ∈ Ioo 0 R := ⟨hr.trans_le hs.1,lt_of_le_of_ne (hs.2.trans htR) hs'⟩
  exact dls_log_height_derivative hb hmin hcont hx hu (hp s hu)

end LeanGeometry.QValued
