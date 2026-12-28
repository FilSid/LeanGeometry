module

import LeanGeometry.Geometry.Kahler.PrimitiveVolumeError
import Mathlib.Util.AssertNoSorry

/-! # Local L¹ error for normalized volume pushforwards -/

open LeanGeometry.Kahler
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    {π : X → E} {ν : Measure X} {μ : Measure E}

example (hπ : Measurable π) {v : X → ℝ}
    (hv : Measurable v) (hn : ∀ x, 0 ≤ v x)
    {c : ℝ} (hc : 0 ≤ c)
    (hV : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = ENNReal.ofReal c • μ)
    {g : E → ℝ} (hg : Measurable g) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (v x * g (π x)))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (c * g y)) :=
  map_density_mul_base hπ hv hn hc hV hg

assert_no_sorry LeanGeometry.Kahler.map_density_mul_base

example [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    (hπ : Measurable π) {K : Set E} (hK : MeasurableSet K)
    {v u m : ι → X → ℝ} {f : ι → E → ℝ} {g : E → ℝ} {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hv : ∀ j, Measurable (v j)) (hn : ∀ j x, 0 ≤ v j x)
    (hg : Measurable g) (hg₀ : ∀ᵐ y ∂μ, 0 ≤ g y) (hgπ : ∀ᵐ x ∂ν, 0 ≤ g (π x))
    (hf : ∀ j, Measurable (f j)) (hf₀ : ∀ j y, 0 ≤ f j y)
    (hV : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (v j x))).map π = ENNReal.ofReal c • μ)
    (hU : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (u j x))).map π =
      μ.withDensity (fun y ↦ ENNReal.ofReal (f j y)))
    (hle : ∀ j, ∀ᵐ x ∂ν, v j x * g (π x) ≤ u j x)
    (hbound : ∀ j, ∀ᵐ x ∂ν, π x ∈ K → u j x - v j x * g (π x) ≤ L * m j x)
    (hmass : Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0)) :
    (∀ j, ∀ᵐ y ∂μ, c * g y ≤ f j y) ∧
      Tendsto (fun j ↦ eLpNorm (f j - (fun y ↦ c * g y)) 1 (μ.restrict K)) l (𝓝 0) :=
  tendsto_eLpNorm_of_vertical_error hπ hK hc hL hv hn hg hg₀ hgπ hf hf₀ hV hU hle hbound hmass

assert_no_sorry LeanGeometry.Kahler.tendsto_eLpNorm_of_vertical_error
