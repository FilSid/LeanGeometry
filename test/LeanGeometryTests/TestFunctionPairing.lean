module

import LeanGeometry.Analysis.TestFunctionPairing
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Util.AssertNoSorry

open MeasureTheory TopologicalSpace TestFunction ContinuousLinearMap LeanGeometry
open scoped Distributions

variable {m : ℕ}
local notation "V" => (Fin (m + 1) → ℂ)
local notation "F" => (V [⋀^Fin (2 * m)]→L[ℝ] ℂ)

example {Ω : Opens V} (L : 𝓓(Ω, F) →ₗ[ℝ] (V → ℂ)) {f g : V → ℝ}
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (A : F),
      let ψ := postcompCLM (toSpanSingleton ℝ A) φ
      Integrable (fun z ↦ f z • L ψ z) ∧ Integrable (fun z ↦ g z • L ψ z) ∧
        (∫ z, f z • L ψ z) = ∫ z, g z • L ψ z)
    (η : 𝓓(Ω, F)) :
    Integrable (fun z ↦ f z • L η z) ∧ Integrable (fun z ↦ g z • L η z) ∧
      (∫ z, f z • L η z) = ∫ z, g z • L η z :=
  integral_smul_testFunction_eq_of_toSpanSingleton L h η

assert_no_sorry LeanGeometry.integral_smul_testFunction_eq_of_toSpanSingleton

local notation "W" => (Fin m → ℂ)

example {Ω : Opens V} (L : 𝓓(Ω, F) →ₗ[ℝ] (V → ℂ)) (M : 𝓓(Ω, F) →ₗ[ℝ] (W → ℂ))
    (h : ∀ (φ : 𝓓(Ω, ℝ)) (A : F),
      let ψ := postcompCLM (toSpanSingleton ℝ A) φ
      Integrable (L ψ) ∧ Integrable (M ψ) ∧ (∫ z, L ψ z) = (2 * Real.pi) • ∫ y, M ψ y)
    (η : 𝓓(Ω, F)) :
    Integrable (L η) ∧ Integrable (M η) ∧ (∫ z, L η z) = (2 * Real.pi) • ∫ y, M η y :=
  integral_eq_smul_integral_of_toSpanSingleton L M (2 * Real.pi) h η

assert_no_sorry LeanGeometry.integral_eq_smul_integral_of_toSpanSingleton
