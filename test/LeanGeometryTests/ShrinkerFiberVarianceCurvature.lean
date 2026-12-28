module

import LeanGeometry.Geometry.Kahler.FiberVarianceCurvature
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Matrix
open scoped ComplexOrder

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

example {R : M} (hR : R.PosSemidef) (u v : V) :
    ‖star u ⬝ᵥ (R *ᵥ v)‖ ^ 2 ≤
      (star u ⬝ᵥ (R *ᵥ u)).re * (star v ⬝ᵥ (R *ᵥ v)).re :=
  norm_curvature_pair_sq_le hR u v

example {G B : M} (hG : G.PosDef) (h : (G * B)ᵀ = G * B) :
    0 ≤ (B * Bᵀᴴ).trace :=
  bochner_trace_nonneg hG h

assert_no_sorry LeanGeometry.Kahler.norm_curvature_pair_sq_le
assert_no_sorry LeanGeometry.Kahler.bochner_trace_nonneg
