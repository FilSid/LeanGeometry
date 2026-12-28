module

import LeanGeometry.Geometry.Kahler.CutoffMass
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

example {D G : X → ℝ} {S : ℕ → X → ℝ}
    (hG : Integrable G μ) (hS : ∀ j, Integrable (S j) μ)
    (hn : ∀ j, (∫ x, S j x ∂μ) = 0)
    (hb : ∀ j, ∀ᵐ x ∂μ, -G x ≤ S j x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun j ↦ S j x) atTop (𝓝 (D x))) : Integrable D μ := by
  exact integrable_of_zero_integrals hG hS hn hb hl

assert_no_sorry LeanGeometry.Kahler.integrable_of_zero_integrals

example [TopologicalSpace X] [BorelSpace X] [T2Space X]
    [IsFiniteMeasureOnCompacts μ] {D : X → ℝ} (hD : Continuous D)
    {K : Set X} (hK : IsCompact K) (hp : ∀ x, x ∉ K → 0 ≤ D x)
    (q : ℕ → X → ℝ) (hq : ∀ j x, q j x ∈ Icc (0 : ℝ) 1)
    (hi : ∀ j, Integrable (fun x ↦ q j x * D x) μ)
    (hn : ∀ j, (∫ x, q j x * D x ∂μ) = 0)
    (hl : ∀ᵐ x ∂μ, D x ≠ 0 → Tendsto (fun j ↦ q j x) atTop (𝓝 1)) :
    Integrable D μ := by
  exact integrable_of_compact_negative_part hD hK hp q hq hi hn hl

assert_no_sorry LeanGeometry.Kahler.integrable_of_compact_negative_part
