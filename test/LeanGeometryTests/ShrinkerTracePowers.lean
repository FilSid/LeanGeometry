module

import LeanGeometry.Geometry.Kahler.RicciTracePowers
import LeanGeometry.Geometry.Kahler.RicciMoments
import Mathlib.Util.AssertNoSorry

/-! Locally constant second and third traces give the Ricci sign at the point. -/

open LeanGeometry.Kahler Filter
open scoped Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "V" => (Fin n → ℂ)

example {P : V → M} {z v : V} {J A B : M} {a : ℝ}
    (hA : A.PosDef) (hB : B.IsHermitian) (ha : 0 < a) (hp : P z = A⁻¹ * B)
    (hd : DifferentiableAt ℝ P z)
    (he : fderiv ℝ P z v = J * P z - P z * J + (2 : ℝ) • (P z ^ 2 - a • P z))
    {c d : ℂ} (hc : ∀ᶠ y in 𝓝 z, (P y ^ 2).trace = c)
    (hd' : ∀ᶠ y in 𝓝 z, (P y ^ 3).trace = d) :
    P z ^ 2 = (a : ℂ) • P z ∧ B.PosSemidef := by
  have h2 := trace_succ_of_constant_trace_power hd he (k := 2) (by decide) hc
  have h3 := trace_succ_of_constant_trace_power hd he (k := 3) (by decide) hd'
  rw [hp] at h2 h3 ⊢
  exact posSemidef_of_trace_moments hA hB ha h2 h3

assert_no_sorry LeanGeometry.Kahler.trace_succ_of_constant_trace_power
