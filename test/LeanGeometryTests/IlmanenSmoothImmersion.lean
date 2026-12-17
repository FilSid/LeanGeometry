module

import LeanGeometry.Geometry.Submanifold.CurvatureEstimate

/-! # The corrected estimate on actual smooth material immersions -/

namespace LeanGeometry.Ilmanen1995.SmoothImmersionTests

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IC" => 𝓘(ℝ, ℂ)
private abbrev Disk : Type := {z : ℂ // z ∈ Metric.ball (0 : ℂ) 2}

section GeneralStatement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example (F : M → E) (hF : ContMDiff IP 𝓘(ℝ, E) 3 F) :
    ∃! μ : Measure M, IsMaterialImmersionArea F μ :=
  existsUnique_materialImmersionArea F hF

example (F : M → E) (hF : ContMDiff IP 𝓘(ℝ, E) 3 F) :
    IsMaterialImmersionArea F (materialImmersionArea F hF) :=
  materialImmersionArea_spec F hF

example {y : E} {R ε : ℝ} (F : M → Metric.ball y R) (hProper : IsProperMap F)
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
  correctedLocalCurvatureEstimate_of_smoothImmersion F hProper hF hImm hR hε hε₁

end GeneralStatement

private abbrev EmptyMaterial : Type := PEmpty

local instance : ChartedSpace Plane EmptyMaterial where
  atlas := ∅
  chartAt := PEmpty.elim
  mem_chart_source := fun x ↦ PEmpty.elim x
  chart_mem_atlas := fun x ↦ PEmpty.elim x

local instance : IsManifold IP ∞ EmptyMaterial := by
  let _ : HasGroupoid EmptyMaterial (contDiffGroupoid ∞ IP) := ⟨by
    intro e _ he _
    change e ∈ (∅ : Set (OpenPartialHomeomorph EmptyMaterial Plane)) at he
    exact (notMem_empty e he).elim⟩
  exact IsManifold.mk

local instance : MeasurableSpace EmptyMaterial := borel EmptyMaterial
local instance : BorelSpace EmptyMaterial := ⟨rfl⟩

private def emptyPosition : EmptyMaterial → Disk := PEmpty.elim

private theorem emptyPosition_proper : IsProperMap emptyPosition := by
  refine (isProperMap_iff_isCompact_preimage).mpr ⟨?_,?_⟩
  · exact continuous_iff_continuousAt.mpr (fun x ↦ PEmpty.elim x)
  · intro K _
    have h : emptyPosition ⁻¹' K = ∅ := eq_empty_iff_forall_notMem.mpr (fun x ↦ PEmpty.elim x)
    rw [h]
    exact isCompact_empty

private theorem emptyPosition_smooth :
    ContMDiff IP IC 3 (fun x : EmptyMaterial ↦ (emptyPosition x : ℂ)) := fun x ↦ PEmpty.elim x

private theorem emptyPosition_immersive :
    ∀ x : EmptyMaterial, Injective (mfderiv IP IC (fun q : EmptyMaterial ↦ (emptyPosition q : ℂ)) x) := fun x ↦ PEmpty.elim x

private noncomputable def planeComplex : Plane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

private noncomputable def diskMaterial : Opens Plane :=
  ⟨planeComplex ⁻¹' Metric.ball (0 : ℂ) 2, Metric.isOpen_ball.preimage planeComplex.continuous⟩

local instance : Nonempty (↥diskMaterial) :=
  ⟨⟨0, by
    change planeComplex 0 ∈ Metric.ball (0 : ℂ) 2
    rw [map_zero, Metric.mem_ball, dist_self]
    norm_num⟩⟩

private noncomputable def diskPosition : (↥diskMaterial) ≃ₜ Disk :=
  planeComplex.toHomeomorph.subtype (fun _ ↦ Iff.rfl)

private theorem diskPosition_proper : IsProperMap diskPosition := diskPosition.isProperMap

private theorem diskPosition_smooth : ContMDiff IP IC 3 (fun x : ↥diskMaterial ↦ (diskPosition x : ℂ)) := by
  exact planeComplex.contDiff.contMDiff.comp contMDiff_subtype_val

private theorem diskPosition_immersive :
    ∀ x : ↥diskMaterial, Injective (mfderiv IP IC (fun q ↦ (diskPosition q : ℂ)) x) := by
  intro x
  have hV : mfderiv IP IP (Subtype.val : ↥diskMaterial → Plane) x = ContinuousLinearMap.id ℝ Plane := by
    exact mfderiv_extChartAt_self (I := IP) (x := x)
  have hA : ContMDiff IP IC 3 (planeComplex : Plane → ℂ) := planeComplex.contDiff.contMDiff
  have hI := mfderiv_comp x (hA.mdifferentiableAt (by decide))
    ((contMDiff_subtype_val (I := IP) (U := diskMaterial) (n := 3)).mdifferentiableAt (by decide))
  have hA' : (mfderiv IP IC (planeComplex : Plane → ℂ) x.val : Plane →L[ℝ] ℂ) =
      planeComplex.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, planeComplex.hasFDerivAt.fderiv]
    rfl
  have hChain : (mfderiv IP IC (planeComplex ∘ (Subtype.val : ↥diskMaterial → Plane)) x : Plane →L[ℝ] ℂ) =
      planeComplex.toContinuousLinearMap := by
    calc
      _ = (mfderiv IP IC (planeComplex : Plane → ℂ) x.val : Plane →L[ℝ] ℂ).comp
          (mfderiv IP IP (Subtype.val : ↥diskMaterial → Plane) x : Plane →L[ℝ] Plane) := hI
      _ = _ := by
        rw [hA', hV]
        rfl
  change Injective (mfderiv IP IC (planeComplex ∘ (Subtype.val : ↥diskMaterial → Plane)) x : Plane →L[ℝ] ℂ)
  rw [hChain]
  exact planeComplex.injective

/-- This fixture genuinely tests relative properness into the open ball. -/
private theorem diskPosition_ambient_not_proper :
    ¬ IsProperMap (fun x : ↥diskMaterial ↦ (diskPosition x : ℂ)) := by
  intro hp
  have hRange : range (fun x : ↥diskMaterial ↦ (diskPosition x : ℂ)) = Metric.ball (0 : ℂ) 2 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (diskPosition x).property
    · intro hz
      exact ⟨diskPosition.symm ⟨z, hz⟩, congrArg Subtype.val (diskPosition.apply_symm_apply ⟨z, hz⟩)⟩
  have hc : IsClosed (Metric.ball (0 : ℂ) 2) := by
    rw [← hRange, ← image_univ]
    exact hp.isClosedMap _ isClosed_univ
  have hb : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 2 := by
    norm_num [Metric.mem_closedBall, dist_zero_right]
  have ho : (2 : ℂ) ∉ Metric.ball (0 : ℂ) 2 := by
    norm_num [Metric.mem_ball, dist_zero_right]
  rw [← closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0), hc.closure_eq] at hb
  exact ho hb

-- The endpoint ε = 1 is allowed and does not require a material point.
example := correctedLocalCurvatureEstimate_of_smoothImmersion (ε := 1)
  emptyPosition emptyPosition_proper emptyPosition_smooth emptyPosition_immersive
  (by norm_num) zero_lt_one le_rfl

-- The disk tests properness relative to the prescribed open ball.
example := correctedLocalCurvatureEstimate_of_smoothImmersion (ε := 1 / 2)
  diskPosition diskPosition_proper diskPosition_smooth diskPosition_immersive
  (by norm_num) (by norm_num) (by norm_num)

end LeanGeometry.Ilmanen1995.SmoothImmersionTests
