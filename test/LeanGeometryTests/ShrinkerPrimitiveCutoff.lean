module

import LeanGeometry.Bridges.Kahler.PrimitiveCutoff
import Mathlib.Util.AssertNoSorry

/-! # Scaled weak trace cutoff tests -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory TopologicalSpace Set
open scoped ContDiff Distributions

variable {d : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "V" => (Fin d → ℂ)
local notation "q" => euclideanModelEquiv d
local notation "M" => Matrix (Fin d) (Fin d) ℂ

example {B : Opens E} {K : Set E} (hK : IsCompact K)
    (hKB : K ⊆ B) :
    ∃ η : 𝓓(B, ℝ), (∀ y, 0 ≤ η y) ∧ (∀ y ∈ K, 1 ≤ η y) :=
  exists_testFunction_ge_one hK hKB

assert_no_sorry LeanGeometry.Kahler.exists_testFunction_ge_one

example (B : Opens E) (β : E → M) (b : E → ℝ)
    (hb : LocallyIntegrableOn b B volume)
    (h : ∀ v : V, let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    (η : 𝓓(B, ℝ)) (c : ℝ) :
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun x ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))).trace.re
    let μ := ENNReal.ofReal c • (volume.restrict (B : Set E))
    Integrable ψ μ ∧ (∀ x, x ∉ tsupport η → ψ x = 0) ∧
      Integrable (fun x ↦ b x * ψ x) μ ∧ Integrable (fun x ↦ η x * (β x).trace.re) μ ∧
      (∫ x, b x * ψ x ∂μ) = ∫ x, η x * (β x).trace.re ∂μ :=
  integral_trace_weakLevi_restrict B β b hb h η c

assert_no_sorry LeanGeometry.Kahler.integral_trace_weakLevi_restrict
