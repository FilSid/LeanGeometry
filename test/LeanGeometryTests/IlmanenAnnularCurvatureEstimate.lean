module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate
import Mathlib.Util.AssertNoSorry

/-! # Client tests for Ilmanen (1995), Theorem 3 on the printed interval `[1, R]`

Independently checks:
1. `correctedLocalCurvatureEstimate_of_smoothImmersion_Icc` using only `[1, R]`
   area control (no `(0, 1)` radii), including `ε = 1` and open-ball endpoints.
2. Recovery of the earlier `(0, R]` interface via `materialImmersionAnnularAreaRatio_le_materialImmersionAreaRatio`.
3. Empty material surface edge case.
4. Direct `lintegral_annulus_radial_weight_le_of_Icc` with no `(0, 1)` assumption.
5. `assert_no_sorry` on all new public declarations.
-/

namespace LeanGeometryTests.IlmanenAnnularCurvatureEstimate

open Function MeasureTheory Set LeanGeometry.Ilmanen1995
open scoped ContDiff ENNReal Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

-- 1. Layer-cake weight bound needs only `[1, R]`.
example {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ρ : α → ℝ) (hρ : Measurable ρ) {R C : ℝ} (hR : 1 < R)
    (hC : 0 ≤ C) (hArea : ∀ S, 1 ≤ S → S ≤ R → μ {x | ρ x < S} ≤ ENNReal.ofReal (C * S ^ 2)) :
    (∫⁻ x in ρ ⁻¹' Ico 1 R, ENNReal.ofReal ((R - ρ x) / ρ x) ∂μ) ≤
      ENNReal.ofReal (C * R * (R - 1)) :=
  lintegral_annulus_radial_weight_le_of_Icc μ ρ hρ hR hC hArea

-- 2. Main Theorem 3 on the printed `[1, R]` interval with `0 < ε ≤ 1`.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        (⨆ s : {s : ℝ // 1 ≤ s ∧ s ≤ R},
          μ (X ⁻¹' Metric.ball y s.val) / ENNReal.ofReal (Real.pi * s.val ^ 2)) :=
  correctedLocalCurvatureEstimate_of_smoothImmersion_Icc F hProper hF hImm hR hε hε₁

-- 3. Endpoint `ε = 1` with only `[1, R]` area ratio.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} {R : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (R - 1) ^ 2) *
        materialImmersionAnnularAreaRatio X μ y R := by
  have h := correctedLocalCurvatureEstimate_of_smoothImmersion_Icc F hProper hF hImm hR
    zero_lt_one le_rfl
  simpa using h

-- 4. Empty material surface edge case.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M] [IsEmpty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) {R ε : ℝ} (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let F : M → Metric.ball y R := fun x ↦ isEmptyElim x
    let hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x : M ↦ (F x : E)) := fun x ↦ isEmptyElim x
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAnnularAreaRatio X μ y R :=
  correctedLocalCurvatureEstimate_of_smoothImmersion_Icc
    (M := M) (fun x ↦ isEmptyElim x)
    (isProperMap_iff_isCompact_preimage.mpr
      ⟨continuous_of_discreteTopology, fun _ _ ↦ Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton⟩)
    (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x) hR hε hε₁

-- 5. Recovering the earlier `(0, R]` interface from the sharper `[1, R]` version.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))
    (hR : 1 < R) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let X : M → E := fun x ↦ (F x : E)
    let μ := materialImmersionArea X hF
    let B := X ⁻¹' Metric.ball y 1
    let B' := X ⁻¹' Metric.ball y R
    ENNReal.ofReal (1 - ε) *
        (∫⁻ x in B, ENNReal.ofReal (materialImmersionSecondFundamentalSq X x) ∂μ) +
      ENNReal.ofReal (8 * Real.pi * (ConnectedComponents.mk '' B).ncard) ≤
      (∫⁻ x in B', ENNReal.ofReal (‖materialImmersionMeanCurvature X x‖ ^ 2) ∂μ) +
      ENNReal.ofReal (4 * Real.pi) * ENat.toENNReal (materialTwiceCappedGenus 2 (univ : Set M)) +
      ENNReal.ofReal (24 * Real.pi * R ^ 2 / (ε * (R - 1) ^ 2)) *
        materialImmersionAreaRatio X μ y R :=
  correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc F hProper hF hImm hR hε hε₁

assert_no_sorry LeanGeometry.Ilmanen1995.lintegral_annulus_radial_weight_le_of_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.lintegral_radial_cutoff_error_le_of_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.integral_curvature_le_of_radial_absorption_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.sharp_localCurvatureEstimate_of_ae_curvature_bound_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.sharp_localCurvatureEstimate_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.annularAreaRatio
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.annularAreaRatio_le_radialAreaRatio
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.area_le_annularAreaRatio_toReal
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.RelativeImmersedSurfaceSlice.correctedLocalCurvatureEstimate_extended_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionAnnularAreaRatio
assert_no_sorry LeanGeometry.Ilmanen1995.materialImmersionAnnularAreaRatio_le_materialImmersionAreaRatio
assert_no_sorry LeanGeometry.Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion_Icc
assert_no_sorry LeanGeometry.Ilmanen1995.correctedLocalCurvatureEstimate_of_smoothImmersion_via_Icc

-- The relative slice uses the same induced area and curvature on the unit ball.
example {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty M] {y : E} {R : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
    (hF : ContMDiff IP 𝓘(ℝ, E) 3 (fun x ↦ (F x : E)))
    (hImm : ∀ x, Injective (mfderiv IP 𝓘(ℝ, E) (fun z ↦ (F z : E)) x))

    (hR : 1 < R) :
    let X : M → E := fun x ↦ (F x : E)
    IntegrableOn (materialImmersionSecondFundamentalSq X) (X ⁻¹' Metric.ball y 1)
      (materialImmersionArea X hF) := by
  obtain ⟨S,hX,hμ,_,hA⟩ := exists_relativeSlice_of_smoothImmersion F hProper hF hImm
  have hc := (S.integrableOn_secondFundamentalSq_unit hR).1
  rw [hA,hX,hμ] at hc
  exact hc

assert_no_sorry exists_relativeSlice_of_smoothImmersion
assert_no_sorry RelativeImmersedSurfaceSlice.integrableOn_secondFundamentalSq_unit

end LeanGeometryTests.IlmanenAnnularCurvatureEstimate
