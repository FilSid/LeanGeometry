module

public import LeanGeometry.MeanCurvatureFlow.Brakke.Integral

/-! # Sudden loss of all mass

The disappearing plane in GMT-stack (DE579F937CAC) uses only nonnegativity of
the test at the jump. The same argument works for any local integral flow.
-/

namespace LeanGeometry.MeanCurvatureFlow.Brakke

open MeasureTheory Set GMT.Varifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {U : Set E} {I : Set ℝ}
  {μ : ℝ → Measure E} {V : ℝ → Measure (E × OpenGA.Grassmannian E m)} {H : ℝ → E → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem drop_integral (τ : ℝ) (f : ℝ → E → ℝ) (μ : ℝ → Measure E) :
    (fun t ↦ ∫ x, f t x ∂((Iio τ).indicator μ t)) =
      (Iio τ).indicator (fun t ↦ ∫ x, f t x ∂μ t) := by
  ext t
  by_cases h : t ∈ Iio τ <;> simp [h]

private theorem WithCurvature.drop_test (h : WithCurvature m U I μ V H) (τ : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hi : Icc a b ⊆ I) {φ : E × ℝ → ℝ} (hp : IsTestOn U a b φ) :
    SatisfiesInequality ((Iio τ).indicator μ) H a b φ := by
  obtain ⟨ha, hb, hs, ht, hle⟩ := h.test a b hab hi φ hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : a ∈ Iio τ <;> simp [h, ha]
  · by_cases h : b ∈ Iio τ <;> simp [h, hb]
  · filter_upwards [hs] with t hst
    by_cases h : t ∈ Iio τ <;> simp [h, hst]
  · rw [drop_integral]
    exact ht.integrable.indicator measurableSet_Iio
  rw [drop_integral, setIntegral_indicator measurableSet_Iio]
  by_cases hbτ : b < τ
  · have hsub : Icc a b ⊆ Iio τ := fun _ hy ↦ hy.2.trans_lt hbτ
    rw [inter_eq_left.mpr hsub, indicator_of_mem hbτ, indicator_of_mem (hab.trans_lt hbτ)]
    exact hle
  rw [indicator_of_notMem hbτ, integral_zero_measure]
  by_cases haτ : a < τ
  · have hsub := Icc_subset_Icc (le_refl a) (le_of_not_gt hbτ)
    have hset : Icc a b ∩ Iio τ = Ico a τ := by
      ext t
      exact ⟨fun ht ↦ ⟨ht.1.1, ht.2⟩,
        fun ht ↦ ⟨⟨ht.1, ht.2.le.trans (le_of_not_gt hbτ)⟩, ht.2⟩⟩
    rw [indicator_of_mem haτ, hset, setIntegral_congr_set Ico_ae_eq_Icc]
    have hτ : τ ∈ Icc a b := ⟨haτ.le, le_of_not_gt hbτ⟩
    have hpos : 0 ≤ ∫ x, φ (x, τ) ∂μ τ := by
      have hu : ∀ᵐ x ∂μ τ, x ∈ U := ae_iff.mpr (h.outside τ (hi hτ))
      exact integral_nonneg_of_ae (hu.mono fun x hx ↦ (hp.1 (x, τ) ⟨hx, hτ⟩).2)
    obtain ⟨K, hK, hKU, hsupp⟩ := hp.2
    have htest : IsTestOn U a τ φ := ⟨fun p hp' ↦ hp.1 p ⟨hp'.1, hsub hp'.2⟩,
      K, hK, hKU, fun t ht ↦ hsupp t (hsub ht)⟩
    exact (sub_le_sub hpos (le_refl _)).trans
      (h.test a τ haτ.le (hsub.trans hi) φ htest).2.2.2.2
  · have hd : Icc a b ∩ Iio τ = ∅ :=
      eq_empty_of_forall_notMem fun _ ht ↦ haτ (lt_of_le_of_lt ht.1.1 ht.2)
    rw [indicator_of_notMem haτ, integral_zero_measure, hd, setIntegral_empty, sub_zero]

/-- A local flow may vanish at any chosen time. At the jump itself the
weight is already zero, even when that time is a test interval endpoint. -/
public theorem IsIntegralBrakkeFlowOn.drop (h : IsIntegralBrakkeFlowOn m U I μ) (τ : ℝ) :
    IsIntegralBrakkeFlowOn m U I ((Iio τ).indicator μ) := by
  obtain ⟨V, H, h⟩ := h
  refine ⟨(Iio τ).indicator V, H, h.positive, h.hypersurface, h.domain, h.interval, ?_,
    ?_, h.measurableCurvature, ?_, ?_, ?_, fun _ _ hab hi _ hp ↦ h.drop_test τ hab hi hp⟩
  · intro t ht
    by_cases htτ : t ∈ Iio τ <;> simp [htτ, h.outside t ht]
  · intro f hf
    rw [drop_integral τ (fun _ ↦ f) μ]
    exact (h.weaklyMeasurable f hf).indicator measurableSet_Iio
  · filter_upwards [h.slices] with t ht
    by_cases htτ : t ∈ Iio τ
    · simpa only [indicator_of_mem htτ] using ht
    rw [indicator_of_notMem htτ, indicator_of_notMem htτ]
    refine ⟨empty_slice_integral h.hypersurface h.domain, by simp [weight], ?_⟩
    have hint : LocallyIntegrableOn (H t) U (0 : Measure E) :=
      integrable_zero_measure.integrableOn.locallyIntegrableOn
    simpa [HasOrthogonalMeanCurvatureOn, HasMeanCurvatureOn, IsOn, weight, firstVariation,
      h.domain] using hint
  · intro a b hi K hK hKU
    obtain ⟨C, hC, hbound⟩ := h.mass a b hi K hK hKU
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    by_cases htτ : t ∈ Iio τ <;> simp [htτ, hbound t ht]
  · intro a b hi K hK hKU
    apply lt_of_le_of_lt _ (h.energy a b hi K hK hKU)
    apply lintegral_mono
    intro t
    by_cases htτ : t ∈ Iio τ <;> simp [htτ]

/-- If a flow was empty throughout a nonempty half-open interval, no interior
test can detect positive mass at its right endpoint. This uses the actual
endpoint in the inequality, even though the time integral ignores that point. -/
public theorem IsIntegralBrakkeFlowOn.no_creation (h : IsIntegralBrakkeFlowOn m U I μ)
    {a b : ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hz : ∀ t ∈ Ico a b, μ t = 0)
    {φ : E × ℝ → ℝ} (hp : IsTestOn U a b φ) :
    (∫ x, φ (x, b) ∂μ b) ≤ 0 := by
  obtain ⟨V, H, h⟩ := h
  have hle := (h.test a b hab.le hi φ hp).2.2.2.2
  have ht : (∫ t in Icc a b, ∫ x, integrand H φ t x ∂μ t) = 0 := by
    rw [← setIntegral_congr_set Ico_ae_eq_Icc]
    have heq : (fun t ↦ ∫ x, integrand H φ t x ∂μ t) =ᵐ[volume.restrict (Ico a b)]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t htm
      rw [hz t htm, integral_zero_measure]
    rw [integral_congr_ae heq, integral_zero]
  rwa [ht, hz a ⟨le_rfl, hab⟩, integral_zero_measure, sub_zero] at hle

end LeanGeometry.MeanCurvatureFlow.Brakke
