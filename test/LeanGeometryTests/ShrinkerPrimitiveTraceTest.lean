module

import LeanGeometry.Bridges.Kahler.PrimitiveTraceTest
import Mathlib.Util.AssertNoSorry

/-! # The flat trace test for the weak base potential -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

variable {d : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "V" => (Fin d → ℂ)
local notation "q" => euclideanModelEquiv d
local notation "M" => Matrix (Fin d) (Fin d) ℂ

example (B : Opens E) (η : 𝓓(B, ℝ)) :
    let χ := (η : E → ℝ) ∘ q
    let Z := fun x ↦ leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))
    Integrable (fun x ↦ (Z x).trace.re) ∧ ∀ x, x ∉ tsupport η → (Z x).trace.re = 0 :=
  integrable_trace_levi_test B η

assert_no_sorry LeanGeometry.Kahler.integrable_trace_levi_test

example (B : Opens E) (β : E → M) (b : E → ℝ)
    (hb : LocallyIntegrableOn b B volume)
    (h : ∀ v : V, let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    (η : 𝓓(B, ℝ)) :
    let χ := (η : E → ℝ) ∘ q
    let Z := fun x ↦ leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))
    Integrable (fun x ↦ (Z x).trace.re * b x) ∧
      Integrable (fun x ↦ η x * (β x).trace.re) ∧
      (∫ x, (Z x).trace.re * b x) = ∫ x, η x * (β x).trace.re :=
  integral_trace_weakLevi B β b hb h η

assert_no_sorry LeanGeometry.Kahler.integral_trace_weakLevi
