module

public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Extension of integral pairings to vector-valued tests -/

public section
namespace LeanGeometry

open MeasureTheory TopologicalSpace TestFunction ContinuousLinearMap
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}

/-- To compare two integral pairings on all vector-valued tests it suffices to
compare them on scalar tests multiplied by constant vectors. -/
theorem integral_smul_testFunction_eq_of_toSpanSingleton
    (L : 𝓓(Ω, F) →ₗ[ℝ] (E → ℂ)) {f g : E → ℝ}
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (A : F),
      let ψ := postcompCLM (toSpanSingleton ℝ A) φ
      Integrable (fun z ↦ f z • L ψ z) ∧ Integrable (fun z ↦ g z • L ψ z) ∧
        (∫ z, f z • L ψ z) = ∫ z, g z • L ψ z)
    (η : 𝓓(Ω, F)) :
    Integrable (fun z ↦ f z • L η z) ∧ Integrable (fun z ↦ g z • L η z) ∧
      (∫ z, f z • L η z) = ∫ z, g z • L η z := by
  let b := Module.finBasis ℝ F
  let φ := fun i ↦ postcompCLM (b.coord i).toContinuousLinearMap η
  have hi := fun i ↦ h (φ i) (b i)
  rw [← sum_postcompCLM_toSpanSingleton_coord b η, map_sum]
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hi i).1),
    integrable_finsetSum _ (fun i _ ↦ (hi i).2.1), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).1), integral_finsetSum _ (fun i _ ↦ (hi i).2.1)]
  exact Finset.sum_congr rfl fun i _ ↦ (hi i).2.2

variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Opens E}
    [MeasureSpace T]

/-- Extend a weighted identity between integrals on two spaces from scalar
tests multiplied by constant vectors to arbitrary vector-valued tests. -/
theorem integral_eq_smul_integral_of_toSpanSingleton
    (L : 𝓓(Ω, F) →ₗ[ℝ] (E → ℂ)) (M : 𝓓(Ω, F) →ₗ[ℝ] (T → ℂ)) (c : ℝ)
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (A : F),
      let ψ := postcompCLM (toSpanSingleton ℝ A) φ
      Integrable (L ψ) ∧ Integrable (M ψ) ∧ (∫ z, L ψ z) = c • ∫ y, M ψ y)
    (η : 𝓓(Ω, F)) :
    Integrable (L η) ∧ Integrable (M η) ∧ (∫ z, L η z) = c • ∫ y, M η y := by
  let b := Module.finBasis ℝ F
  let φ := fun i ↦ postcompCLM (b.coord i).toContinuousLinearMap η
  have hi := fun i ↦ h (φ i) (b i)
  rw [← sum_postcompCLM_toSpanSingleton_coord b η, map_sum, map_sum]
  refine ⟨integrable_finsetSum' _ (fun i _ ↦ (hi i).1),
    integrable_finsetSum' _ (fun i _ ↦ (hi i).2.1), ?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).1), integral_finsetSum _ (fun i _ ↦ (hi i).2.1),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hi i).2.2

end LeanGeometry
