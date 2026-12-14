module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # Time integration of a Gaussian mass and defect inequality -/

namespace LeanGeometry.Ilmanen1995

open Filter MeasureTheory intervalIntegral ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-- A localized differential inequality gives mass plus integrated defect.
Only continuity at the closed time endpoints is needed. -/
public theorem mass_add_intervalIntegral_le_of_hasDerivAt
    {a b : ℝ} (hab : a ≤ b) {M M' W : ℝ → ℝ}
    (hM : ContinuousOn M (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hDeriv : ∀ s ∈ Ioo a b, HasDerivAt M (M' s) s)
    (hLoss : ∀ s ∈ Ioo a b, M' s + W s ≤ 0) :
    M b + (∫ s in a..b, W s) ≤ M a := by
  let P (s : ℝ) := ∫ u in a..s, W u
  have hWI := hW.intervalIntegrable_of_Icc (μ := volume) hab
  have hContP : ContinuousOn P (Icc a b) := by
    have hU : IntegrableOn W (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hW.integrableOn_Icc
    rw [← uIcc_of_le hab]
    exact continuousOn_primitive_interval hU
  have hPrim (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt P (W s) s := by
    have hs' : Icc a b ∈ 𝓝 s := mem_of_superset (Ioo_mem_nhds hs.1 hs.2) Ioo_subset_Icc_self
    have hc : ContinuousAt W s := (hW s (Ioo_subset_Icc_self hs)).continuousAt hs'
    have hm := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hW.mono Ioo_subset_Icc_self) s hs
    apply integral_hasDerivAt_right _ hm hc
    exact hWI.mono_set (by rw [uIcc_of_le hs.1.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2.le)
  have hAnti : AntitoneOn (fun s ↦ M s + P s) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦ M' s + W s)
      (convex_Icc _ _) (hM.add hContP)
    · rw [interior_Icc]
      exact fun s hs ↦ ((hDeriv s hs).add (hPrim s hs)).hasDerivWithinAt
    · simpa only [interior_Icc]
  simpa only [P, integral_same, add_zero] using hAnti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- A nonnegative measurable spacetime density bounded in extended integral
has genuinely integrable slice energies almost everywhere and a genuine
Bochner time integral bounded by the same real constant. -/
public theorem intervalIntegrable_and_integral_le_of_lintegral_compProd
    {P : Type*} [MeasurableSpace P] (μ : Kernel ℝ P) [IsSFiniteKernel μ]
    {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D) (W : ℝ × P → ℝ) (hW : Measurable W)
    (hW₀ : ∀ s ∈ Ioc a b, ∀ p, 0 ≤ W (s, p))
    (h : (∫⁻ s in Ioc a b, ∫⁻ p, ENNReal.ofReal (W (s, p)) ∂(μ s)) ≤ ENNReal.ofReal D) :
    (∀ᵐ s ∂(volume.restrict (Icc a b)), Integrable (fun p ↦ W (s, p)) (μ s)) ∧
      IntervalIntegrable (fun s ↦ ∫ p, W (s, p) ∂(μ s)) volume a b ∧
      (∫ s in a..b, ∫ p, W (s, p) ∂(μ s)) ≤ D := by
  let ν := (volume.restrict (Ioc a b)) ⊗ₘ μ
  have hW₀' : 0 ≤ᵐ[ν] W := by
    have hS : ∀ᵐ z ∂ν, z.1 ∈ Ioc a b :=
      Measure.ae_compProd_of_ae_fst μ measurableSet_Ioc (ae_restrict_mem measurableSet_Ioc)
    exact hS.mono fun z hz ↦ hW₀ z.1 hz z.2
  have hLin : (∫⁻ z, ENNReal.ofReal (W z) ∂ν) ≤ ENNReal.ofReal D := by
    rw [Measure.lintegral_compProd hW.ennreal_ofReal]
    exact h
  have hInt : Integrable W ν :=
    (integrable_toReal_of_lintegral_ne_top hW.ennreal_ofReal.aemeasurable
      (ne_of_lt (hLin.trans_lt ENNReal.ofReal_lt_top))).congr
      (hW₀'.mono (fun z hz ↦ ENNReal.toReal_ofReal hz))
  obtain ⟨hSlice, hTime⟩ := (Measure.integrable_compProd_iff hInt.aestronglyMeasurable).1 hInt
  have hEnergy : Integrable (fun s ↦ ∫ p, W (s, p) ∂(μ s)) (volume.restrict (Ioc a b)) := by
    refine hTime.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply MeasureTheory.integral_congr_ae
    exact ae_of_all _ fun p ↦ Real.norm_of_nonneg (hW₀ s hs p)
  have hBound : (∫ z, W z ∂ν) ≤ D := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hW₀'] at hLin
    exact (ENNReal.ofReal_le_ofReal_iff hD).mp hLin
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hEnergy, ?_⟩
  · rw [← restrict_Ioc_eq_restrict_Icc]
    exact hSlice
  · rw [integral_of_le hab]
    calc
      _ = ∫ z, W z ∂ν := (Measure.integral_compProd hInt).symm
      _ ≤ D := hBound

end LeanGeometry.Ilmanen1995
