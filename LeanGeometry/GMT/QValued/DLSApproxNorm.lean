module

public import LeanGeometry.GMT.QValued.DLSApproxTails

/-! # Norm estimates on the exceptional set -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Module TopologicalSpace
open scoped ENNReal NNReal
attribute [local instance] matchingMetric

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {S : Set X}

theorem dlsOnNorm_le (S : Set X) {g : X → ℝ} (hg : MemLp g p μ) :
    dlsOnNorm p μ S g ≤ (eLpNorm g p μ).toReal :=
  ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem dlsOnNorm_const (p : ℝ≥0∞) (μ : Measure X) (S : Set X) {c : ℝ} (hc : 0 ≤ c) :
    dlsOnNorm p μ S (fun _ => c) = c * dlsOnNorm p μ S (fun _ => 1) := by
  have he : (fun _ : X => c) = c • (fun _ : X => (1:ℝ)) := by ext; simp
  rw [he,dlsOnNorm,dlsOnNorm,eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,
    Real.norm_of_nonneg hc]

private theorem inv_exp_range (hp : 1 ≤ p) : 1/p.toReal ∈ Icc (0:ℝ) 1 := by
  rcases eq_or_ne p ∞ with rfl|ht
  · simp
  refine ⟨by positivity,?_⟩
  rw [one_div]
  exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono ht hp)

/-- Uniform in p, including p = ∞. -/
theorem dlsOnNorm_one_le (hp : 1 ≤ p) [IsFiniteMeasure μ] (S : Set X) :
    dlsOnNorm p μ S (fun _ => 1) ≤ max 1 (μ.real univ) := by
  rcases eq_or_ne μ 0 with rfl|hμ
  · simp [dlsOnNorm]
  refine (dlsOnNorm_le S (memLp_const _)).trans ?_
  rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' hμ,eNorm_one,one_mul,
    ← ENNReal.toReal_rpow, measureReal_def]
  rcases le_total (μ univ).toReal 1 with h|h
  · exact (Real.rpow_le_one ENNReal.toReal_nonneg h (inv_exp_range hp).1).trans
      (le_max_left _ _)
  exact (Real.rpow_le_rpow_of_exponent_le h (inv_exp_range hp).2).trans
    (by rw [Real.rpow_one]; exact le_max_right _ _)

/-- If the discarded set is smaller than half the domain,
the constant one retains a fixed positive Lᵖ norm on the complement. -/
private theorem dlsOnNorm_one_ge (hp : 1 ≤ p) [IsFiniteMeasure μ]
    (hS : μ S < μ univ / 2) :
    min 1 (μ.real univ / 2) ≤ dlsOnNorm p μ Sᶜ (fun _ => 1) := by
  have h : μ univ / 2 ≤ μ Sᶜ := by
    by_contra! h
    have hu := measure_union_le (μ := μ) S Sᶜ
    rw [union_compl_self] at hu
    exact not_lt.mpr hu ((ENNReal.add_lt_add hS h).trans_eq (ENNReal.add_halves _))
  have hpos := (zero_le.trans_lt hS).trans_le h
  have ht := measure_ne_top μ Sᶜ
  have h1 : μ.real univ / 2 ≤ (μ Sᶜ).toReal := by
    simpa only [measureReal_def,ENNReal.toReal_div,ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono ht h
  rw [dlsOnNorm,eLpNorm_const _ (zero_lt_one.trans_le hp).ne'
    (mt Measure.restrict_eq_zero.mp hpos.ne'),eNorm_one,one_mul,
    Measure.restrict_apply_univ,← ENNReal.toReal_rpow]
  rcases le_total (μ Sᶜ).toReal 1 with hle|hle
  · refine (min_le_right _ _).trans (h1.trans ?_)
    simpa using Real.rpow_le_rpow_of_exponent_ge
      (ENNReal.toReal_pos hpos.ne' ht) hle (inv_exp_range hp).2
  exact (min_le_left _ _).trans (Real.one_le_rpow hle (inv_exp_range hp).1)

/-- The size of an Lᵖ class is bounded by its local majorant on
the exceptional set if it vanishes almost everywhere outside it. -/
theorem dlsOnNorm_gap_le [IsFiniteMeasure μ] (hp : 1 ≤ p)
    {g : X → ℝ} (hg : MemLp g p μ) {c : ℝ} (hc : 0 ≤ c)
    (u : Lp ℝ p μ) (hs : ∀ᵐ x ∂μ, x ∉ S → u x = 0)
    (hu : ∀ᵐ x ∂μ, |u x| ≤ g x + c) :
    ‖u‖ ≤ dlsOnNorm p μ S g + c * dlsOnNorm p μ S (fun _ => 1) := by
  have he : (u : X → ℝ) =ᵐ[μ] S.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ S
    · exact (indicator_of_mem h _).symm
    rw [indicator_of_notMem h,hx h]
  have hl : eLpNorm (u : X → ℝ) p μ = eLpNorm (u : X → ℝ) p (μ.restrict S) := by
    rw [eLpNorm_congr_ae he,← eLpNorm_restrict_eq_of_support_subset
      ((Lp.aestronglyMeasurable _).congr he) (show Function.support (S.indicator u) ⊆ S from support_indicator_subset)]
    exact eLpNorm_congr_ae (ae_restrict_of_ae he.symm)
  have h₁ := (hg.mono_measure (show μ.restrict S ≤ μ from Measure.restrict_le_self)).eLpNorm_lt_top.ne
  have h₂ := (memLp_const (μ := μ.restrict S) (p := p) c).eLpNorm_lt_top.ne
  rw [Lp.norm_def,hl,← dlsOnNorm_const _ _ _ hc,dlsOnNorm,dlsOnNorm,
    ← ENNReal.toReal_add h₁ h₂]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩) (le_trans ?_ (eLpNorm_add_le hp))
  apply eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _).restrict
  filter_upwards [ae_restrict_of_ae hu] with x hx
  exact (Real.norm_eq_abs _).trans_le hx

/-- A constant lower bound on the good set is controlled by the
norm of the input. This replaces a second use of Poincaré. -/
theorem dls_const_le_norm [IsFiniteMeasure μ] (hp : 1 ≤ p)
    {g : X → ℝ} (hg : MemLp g p μ) {c : ℝ}
    (hs : μ S < μ univ / 2) (h : ∀ᵐ x ∂μ, x ∉ S → c ≤ g x) (hsm : NullMeasurableSet S μ) :
    c ≤ (min 1 (μ.real univ / 2))⁻¹ * (eLpNorm g p μ).toReal := by
  rcases le_total c 0 with hc|hc
  · exact hc.trans (by positivity)
  have hpos : 0 < μ.real univ := ENNReal.toReal_pos
    ((zero_le.trans_lt hs).trans_le ENNReal.half_le_self).ne' (measure_ne_top _ _)
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (dlsOnNorm_one_ge hp hs) hc).trans ?_
  rw [← dlsOnNorm_const _ _ _ hc,dlsOnNorm]
  refine ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (le_trans ?_
    (eLpNorm_mono_measure g (Measure.restrict_le_self (s := Sᶜ))))
  apply eLpNorm_mono_ae_real aestronglyMeasurable_const
  filter_upwards [ae_restrict_mem₀ hsm.compl,ae_restrict_of_ae h] with x hx hx'
  exact (Real.norm_of_nonneg hc).trans_le (hx' hx)

end LeanGeometry.QValued
