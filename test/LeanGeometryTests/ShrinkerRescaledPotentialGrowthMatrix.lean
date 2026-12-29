module

import LeanGeometry.Analysis.RescaledPotentialGrowthMatrix
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry Set Matrix
open scoped MatrixOrder ComplexOrder Topology

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

example {W A : Mat} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef) :
    let D := fun u : ℝ ↦ (u • W + (1 - u) • A).det.re / W.det.re
    ∃ r : ℕ, r ≤ n ∧ ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧
      (∀ u ∈ Ioc (0 : ℝ) 1, u ^ r * D u / u ^ n ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun u : ℝ ↦ u ^ r * D u / u ^ n) (𝓝[>] 0) (𝓝 c) ∧
      (c = 1 → let P := W⁻¹ * A
        P ^ 2 = P ∧ P.trace = (r : ℂ)) :=
  exists_det_ratio_order hw ha hle

example {D : ℝ → ℝ} {r d : ℕ} {c : ℝ} (hr : r ≤ d)
    (h : Tendsto (fun u : ℝ ↦ u ^ r * D u / u ^ n) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun u : ℝ ↦ u ^ d * D u / u ^ n) (𝓝[>] 0) (𝓝 (0 ^ (d - r) * c)) :=
  tendsto_higher_ratio_order hr h

example {W A : Mat} {d : ℕ} (hw : W.PosDef)
    (ha : A.PosSemidef) (hle : (W - A).PosSemidef)
    (h : Tendsto (fun u : ℝ ↦ u ^ d *
      ((u • W + (1 - u) • A).det.re / W.det.re) / u ^ n) (𝓝[>] 0) (𝓝 1)) :
    let P := W⁻¹ * A
    P ^ 2 = P ∧ P.trace = (d : ℂ) :=
  projection_trace_of_det_ratio_limit hw ha hle h

assert_no_sorry LeanGeometry.exists_det_ratio_order
assert_no_sorry LeanGeometry.tendsto_higher_ratio_order
assert_no_sorry LeanGeometry.projection_trace_of_det_ratio_limit
