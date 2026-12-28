module

import LeanGeometry.Geometry.Kahler.PrimitiveEstimate
import Mathlib.Util.AssertNoSorry

/-! # Local Schur mass from two normalised vertical pushforwards -/

open LeanGeometry.Kahler
open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {π : X → Y} {l : Filter I}

example {v : X → ℝ} (hπ : Measurable π)
    (hv : AEMeasurable v ν) (hn : ∀ᵐ x ∂ν, 0 ≤ v x)
    (hmap : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = μ)
    {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ v x * f (π x)) ν ∧ (∫ x, v x * f (π x) ∂ν) = ∫ y, f y ∂μ :=
  integral_mul_of_map_density hπ hv hn hmap hf

assert_no_sorry LeanGeometry.Kahler.integral_mul_of_map_density

example {K K' : Set Y} {U V W G m : I → X → ℝ}
    {χ ψ θ b : Y → ℝ} {ε : I → ℝ} {a : ℝ}
    (hπ : Measurable π) (hK : MeasurableSet K)
    (hχ : ∀ y, 0 ≤ χ y) (hχK : ∀ y ∈ K, 1 ≤ χ y)
    (hψ : Integrable ψ μ) (hs : ∀ y, y ∉ K' → ψ y = 0)
    (hb : Integrable (fun y ↦ b y * ψ y) μ) (hθ : Integrable (fun y ↦ χ y * θ y) μ)
    (hweak : (∫ y, b y * ψ y ∂μ) = ∫ y, χ y * θ y ∂μ)
    (hV : ∀ j, AEMeasurable (V j) ν) (hV₀ : ∀ j, ∀ᵐ x ∂ν, 0 ≤ V j x)
    (hVπ : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (V j x))).map π = μ)
    (hW : ∀ j, AEMeasurable (W j) ν) (hW₀ : ∀ j, ∀ᵐ x ∂ν, 0 ≤ W j x)
    (hWπ : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (W j x))).map π = μ)
    (hu : TendstoUniformlyOn (fun j x ↦ U j x - b (π x)) 0 l (π ⁻¹' K'))
    (hε : Tendsto ε l (𝓝 0))
    (hG : ∀ j, Integrable (fun x ↦ χ (π x) * G j x) ν)
    (hi : ∀ j, Integrable (fun x ↦ W j x * (U j x * ψ (π x))) ν)
    (htest : ∀ j, (∫ x, χ (π x) * G j x ∂ν) =
      ε j * a + ∫ x, W j x * (U j x * ψ (π x)) ∂ν)
    (hm : ∀ j, ∀ᵐ x ∂ν, 0 ≤ m j x ∧ m j x = G j x - V j x * θ (π x)) :
    Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0) :=
  tendsto_lintegral_of_trace_test hπ hK hχ hχK hψ hs hb hθ hweak hV hV₀ hVπ hW hW₀ hWπ hu hε
    hG hi htest hm

assert_no_sorry LeanGeometry.Kahler.tendsto_lintegral_of_trace_test
