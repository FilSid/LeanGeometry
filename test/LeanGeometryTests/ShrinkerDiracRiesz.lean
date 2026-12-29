module

import LeanGeometry.Analysis.DiracRiesz
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.DiracCompletion MeasureTheory
open scoped Distributions ContDiff

section Representation

variable {X M : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup M] [Module ℂ M]

example (F : M →ₗ[ℂ] (X → ℂ)) (hF : ∀ v, MemLp (F v) 2 μ)
    (ℓ : M →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm (F v) 2 μ).toReal) :
    ∃ u : X → ℂ, MemLp u 2 μ ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * F v x ∂μ :=
  exists_integral_mul_of_le_eLpNorm F hF ℓ h

example {K : Set X} (hK : MeasurableSet K)
    (F : M →ₗ[ℂ] (X → ℂ)) (hF : ∀ v, MemLp (F v) 2 (μ.restrict K))
    (ℓ : M →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm (F v) 2 (μ.restrict K)).toReal) :
    ∃ u : X → ℂ, MemLp u 2 μ ∧ Function.support u ⊆ K ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * F v x ∂μ :=
  exists_supported_integral_mul_of_le_eLpNorm hK F hF ℓ h

end Representation

section Tests

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
  {Ω : TopologicalSpace.Opens V}

example (ℓ : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm v 2 μ).toReal) :
    ∃ u : V → ℂ, MemLp u 2 μ ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * v x ∂μ :=
  exists_integral_mul_test ℓ h

example {K : Set V} (hK : MeasurableSet K)
    (ℓ : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm v 2 (μ.restrict K)).toReal) :
    ∃ u : V → ℂ, MemLp u 2 μ ∧ Function.support u ⊆ K ∧ (eLpNorm u 2 μ).toReal ≤ |C| ∧
      ∀ v, ℓ v = ∫ x, u x * v x ∂μ :=
  exists_supported_integral_mul_test hK ℓ h

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set V} (hK : MeasurableSet K) (ℓ : (ι → 𝓓(Ω, ℂ)) →ₗ[ℂ] ℂ) {C : ι → ℝ}
    (h : ∀ i v, ‖ℓ (Pi.single i v)‖ ≤ C i * (eLpNorm v 2 (μ.restrict K)).toReal) :
    ∃ u : ι → V → ℂ, (∀ i, MemLp (u i) 2 μ) ∧ (∀ i, Function.support (u i) ⊆ K) ∧
      (∀ i, (eLpNorm (u i) 2 μ).toReal ≤ |C i|) ∧
      ∀ v, ℓ v = ∑ i, ∫ x, u i x * v i x ∂μ :=
  exists_supported_integral_mul_test_pi hK ℓ h

end Tests

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens V} {K : Set V} (hK : IsCompact K)
    (ℓ : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ v, ‖ℓ v‖ ≤ C * (eLpNorm v 2 (μ.restrict K)).toReal) :
    ∃ u : V → ℂ, MemLp u 2 μ ∧ Function.support u ⊆ K ∧
      ∀ (v : V → ℂ) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω),
        ℓ ⟨v, hv, hc, hs⟩ = ∫ x, u x * v x ∂μ := by
  obtain ⟨u, hu, hs, _, heq⟩ := exists_supported_integral_mul_test hK.measurableSet ℓ h
  exact ⟨u, hu, hs, fun v hv hc ht ↦ heq ⟨v, hv, hc, ht⟩⟩

assert_no_sorry exists_integral_mul_of_le_eLpNorm
assert_no_sorry exists_supported_integral_mul_of_le_eLpNorm
assert_no_sorry exists_integral_mul_test
assert_no_sorry exists_supported_integral_mul_test
assert_no_sorry exists_supported_integral_mul_test_pi
