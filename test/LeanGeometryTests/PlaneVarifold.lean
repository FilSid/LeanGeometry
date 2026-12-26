module

import LeanGeometry.Bridges.Varifold.Plane
import LeanGeometry.Bridges.Varifold.Density
import LeanGeometry.GMT.Varifold.StationaryPlane
import LeanGeometry.GMT.Rectifiable.Density
import Mathlib.Util.AssertNoSorry

/-! A nonzero integral stationary varifold with a prescribed area measure. -/

open LeanGeometry.Compat LeanGeometry.GMT LeanGeometry.GMT.Varifold MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}

example (P : OpenGA.Grassmannian E m) :
    ∃ V : Measure (E × OpenGA.Grassmannian E m), V ≠ 0 ∧
      weight V = μHE[m].restrict (P.plane : Set E) ∧
      IsIntegralOn univ V ∧ IsStationaryOn univ V :=
  ⟨planeVarifold P, planeVarifold_ne_zero P, weight_planeVarifold P,
    isIntegralOn_planeVarifold P, isStationaryOn_planeVarifold P⟩

-- Real multiplicities preserve stationarity. The weight, density and tangent
-- must all carry the same factor, even when it is not an integer.
example (P : OpenGA.Grassmannian E m) {x : E} (hx : x ∈ P.plane) {θ : ℝ} (hθ : 0 < θ) :
    let V := ENNReal.ofReal θ • planeVarifold P
    IsStationaryOn univ V ∧ HasDensityAt m (weight V) x (ENNReal.ofReal θ) ∧
      HasFlatTangentAt (weight V) x P θ := by
  intro V
  have hs := isStationaryOn_planeVarifold P
  have hw : weight V = ENNReal.ofReal θ • weight (planeVarifold P) := by
    rw [weight, weight, Measure.map_smul _ measurable_fst.aemeasurable]
  refine ⟨⟨⟨isOpen_univ, by simp, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro K hK hKU
    rw [hw, smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs.1.2.2 K hK hKU)
  · intro X hX
    rw [firstVariation, integral_smul_measure, ← firstVariation, hs.2 hX, smul_zero]
  · rw [hw, weight_planeVarifold]
    have hd := (hasUnitTangentAt_plane hx).hasDensityAt
    unfold HasDensityAt massRatio at hd ⊢
    simpa only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc,
      mul_one] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal θ) hd (Or.inl one_ne_zero)
  · rw [hw, weight_planeVarifold]
    simpa only [mul_one] using HasFlatTangentAt.smul (hasUnitTangentAt_plane hx) hθ

assert_no_sorry LeanGeometry.Compat.toPaperLib_planeVarifold
assert_no_sorry LeanGeometry.Compat.planeVarifold_ne_zero
assert_no_sorry LeanGeometry.Compat.weight_planeVarifold
assert_no_sorry LeanGeometry.Compat.isIntegralOn_planeVarifold
assert_no_sorry LeanGeometry.Compat.isStationaryOn_planeVarifold

-- The density entry also exposes the curvature comparison.
assert_no_sorry LeanGeometry.Compat.toPaperLib_curvature

assert_no_sorry LeanGeometry.Compat.planeVarifold
assert_no_sorry LeanGeometry.GMT.HasFlatTangentAt
