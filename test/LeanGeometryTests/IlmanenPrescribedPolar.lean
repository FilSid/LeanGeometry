module

import LeanGeometry.Ilmanen1995.PrescribedPolar
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenPrescribedPolar

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.PrescribedMode
open Real Metric Set

assert_no_sorry dir
assert_no_sorry point
assert_no_sorry traceH
assert_no_sorry defect
assert_no_sorry annulusEnergy
assert_no_sorry angular_energy_lower
assert_no_sorry annulus_energy_lower
assert_no_sorry shrinker_trace_oscillation
assert_no_sorry shrinker_energy_lower
assert_no_sorry shrinker_curvature_sq_le
assert_no_sorry annulus_energy_le_defect_integral
assert_no_sorry shrinker_curvature_sq_le_of_planar_defect
assert_no_sorry selected_curvature_le

local notation "P" => ℝ × ℝ
local notation "D" => fderiv ℝ
local notation "e₁" => ((1, 0) : P)

example {E : Type*} [MetricSpace E]
    {S : Set E} {p : E} {s R ε η δ : ℝ} {k : E → ℝ}
    (hS : IsCompact S) (hk : ContinuousOn k S)
    (hs : 0 < s) (hsR : s ≤ R) (hsmall : s * R ≤ ε) (hε : ε ≤ 1/1024)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/512) (herr : ε ^ 2 + 2048 * η ≤ δ ^ 2)
    (hchart : ∀ q ∈ S, ∀ L : ℝ, 0 < L → 256 * L ≤ s / 2 - dist q p →
      0 < k q → L * k q ≤ 1/256 →
      (∀ y ∈ S ∩ ball q (8 * L), k y ≤ 2 * k q) →
      ∃ (z : P) (u : P → ℝ), ‖z‖ ≤ R ∧ |u z| ≤ R ∧
        IsClassicalShrinkerGraphOn u (ball z (2 * L)) ∧ D u z = 0 ∧
        D (D u) z e₁ e₁ = k q ∧ (∀ y ∈ ball z L, ‖D (D u) y‖ ≤ 8 * k q) ∧
        (∫ y in closedBall z L, defect u z y ^ 2) ≤ π * η * L ^ 4) :
    ∀ x ∈ S ∩ closedBall p (s / 8), k x ≤ 2048 * δ / s := by
  intro x hx
  rw [le_div_iff₀ hs, mul_comm]
  exact selected_curvature_le hS hk hs hsR hsmall hε hη hδ hδ' herr hchart x
    ⟨hx.1, mem_ball.mpr (by linarith [mem_closedBall.mp hx.2])⟩

end LeanGeometryTests.IlmanenPrescribedPolar
