module

import LeanGeometry.Bridges.Kahler.ShrinkerCircleBranchModel
import LeanGeometry.Geometry.Complex.ReflectionPowerVolume
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler MeasureTheory Set MulAction KAWA Complex
open scoped Manifold ContDiff Topology ENNReal

section
variable {H E : Type*} [Group H] [Finite H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    {ρ : ContRepresentation ℂ H E} {D : Submodule ℂ E} (B : ReflectionCoordinates ρ D)
    (μ : Measure E) [μ.IsAddHaarMeasure]
local notation "r" => (Nat.card (linearFixingSubgroup ρ D))

example :
    (μ.withDensity (fun z ↦ ENNReal.ofReal (normSq (fderiv ℂ B.normalPower z).toLinearMap.det))).map
      B.normalPower = (r : ℝ≥0∞) • μ :=
  B.map_normalPower_withDensity μ

example {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun z ↦ normSq (fderiv ℂ B.normalPower z).toLinearMap.det * f (B.normalPower z)) μ ∧
      (∫ z, normSq (fderiv ℂ B.normalPower z).toLinearMap.det * f (B.normalPower z) ∂μ) =
        (r : ℝ) * ∫ z, f z ∂μ :=
  B.integral_normalPower μ hf

end

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
    [MulAction Circle X] [ContinuousSMul Circle X]
    (hw : IsPositiveForm w) (u : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (hgen : ∀ (b : X) (q : Chart n X), b ∈ q.val.source →
      HasDerivAt (fun s ↦ q.val (Circle.exp s • b)) (Complex.I • hw.chartGradient u q (q.val b)) 0)
    (t : ℝ) (x : hw.circleLevel u hgen t)

local notation "E" => (Fin (n - 1) → ℂ)
variable (C : hw.CircleQuotientChart u hgen t x) (D : Submodule ℂ (Fin (n - 1) → ℂ))
    (P : C.BranchPowerChart D) (μ : Measure (Fin (n - 1) → ℂ)) [μ.IsAddHaarMeasure]
local notation "r" => (Nat.card (linearFixingSubgroup C.ρ D))
local notation "q" => P.B.normalPower
local notation "J" => (fun z ↦
  normSq (LinearMap.det (ContinuousLinearMap.toLinearMap (fderiv ℂ q z))))

-- Invariance of the actual chart ensures that its image has every sheet.
private theorem map_restrict_branchPowerChart :
    ((μ.withDensity (fun z ↦ ENNReal.ofReal (J z))).restrict P.U).map q =
      (r : ℝ≥0∞) • μ.restrict (q '' P.U) := by
  let := C.finite
  have ht := (P.B.isOpenMap_normalPower P.U P.isOpen_U).measurableSet
  conv_lhs => rw [← P.B.preimage_image_normalPower P.invariant]
  rw [← Measure.restrict_map P.B.contDiff_normalPower.continuous.measurable ht,
    P.B.map_normalPower_withDensity μ, Measure.restrict_smul]

private theorem integral_branchPowerChart {f : E → ℝ} (hf : IntegrableOn f (q '' P.U) μ) :
    IntegrableOn (fun z ↦ J z * f (q z)) P.U μ ∧
      (∫ z in P.U, J z * f (q z) ∂μ) = (r : ℝ) * ∫ z in q '' P.U, f z ∂μ := by
  let := C.finite
  have ht := (P.B.isOpenMap_normalPower P.U P.isOpen_U).measurableSet
  have h := P.B.integral_normalPower μ (hf.integrable_indicator ht)
  have he : (fun z ↦ J z * (q '' P.U).indicator f (q z)) =
      P.U.indicator (fun z ↦ J z * f (q z)) := by
    funext z
    conv_rhs => rw [← P.B.preimage_image_normalPower P.invariant, indicator_mul_right]
    rfl
  rwa [he, integrable_indicator_iff P.isOpen_U.measurableSet,
    integral_indicator P.isOpen_U.measurableSet, integral_indicator ht] at h

assert_no_sorry LeanGeometry.ReflectionCoordinates.map_normalPower_withDensity
assert_no_sorry LeanGeometry.ReflectionCoordinates.integral_normalPower
assert_no_sorry map_restrict_branchPowerChart
assert_no_sorry integral_branchPowerChart
