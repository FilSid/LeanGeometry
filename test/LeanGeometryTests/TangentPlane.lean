module

import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.Util.AssertNoSorry

/-! A double plane has multiplicity two at every point and admits no unit-plane blow-up. -/

open LeanGeometry.GMT MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (P : OpenGA.Grassmannian E m) {x : E} (hx : x ∈ P.plane) :
    HasUnitTangentAt (P.plane : Set E) x P :=
  hasUnitTangentAt_plane hx

example (P Q : OpenGA.Grassmannian E m) {x : E} (hx : x ∈ P.plane) :
    let μ := ENNReal.ofReal 2 • (μHE[m] : Measure E).restrict (P.plane : Set E)
    HasFlatTangentAt μ x P 2 ∧ ¬ HasFlatTangentAt μ x Q 1 := by
  intro μ
  have h : HasFlatTangentAt μ x P 2 := by
    simpa only [mul_one] using HasFlatTangentAt.smul (hasUnitTangentAt_plane hx) zero_lt_two
  exact ⟨h, fun h' ↦ (one_lt_two : (1 : ℝ) < 2).ne' (h.unique h').2⟩

assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.smul
assert_no_sorry LeanGeometry.GMT.restrict_plane_eq_map
assert_no_sorry LeanGeometry.GMT.hasUnitTangentAt_plane
assert_no_sorry LeanGeometry.GMT.setIntegral_plane_pos
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt.unique
