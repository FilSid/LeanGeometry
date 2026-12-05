module

public import LeanGeometry.Ilmanen1995.PlanarCoarea
import LeanGeometry.Ilmanen1995.ScalarSard

/-! # Scalar coarea including exceptional levels of a planar chart -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

local notation "Plane" => ℝ × ℝ
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar coarea for a planar material domain. The critical locus has zero
gradient, and Sard identifies almost every full fiber with its regular part.
All area and arclength are measured on the material domain. -/
public theorem exists_lintegral_coarea_planar (F : Plane → E) {U : Set Plane}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hImm : ∀ z ∈ U, Injective (fderiv ℝ F z))
    (f : Plane → ℝ) (hf : ContDiffOn ℝ 2 f U) :
    let R := {z ∈ U | fderiv ℝ f z ≠ 0}
    ∃ (e : ℕ → OpenPartialHomeomorph Plane Plane) (p : ℕ → Plane → Plane)
      (slice : ℝ → Measure Plane),
      (⋃ i, (e i).source) = R ∧
      (∀ i, Measurable (p i) ∧ EqOn (p i) (e i).symm (e i).target ∧
        EqOn (Prod.fst ∘ e i) f (e i).source) ∧
      (∀ i u, (slice u).restrict (e i).source =
        (volume.withDensity (fun s ↦ coareaSliceDensity (F ∘ p i) (e i).target (u, s))).map
          (fun s ↦ p i (u, s))) ∧
      (∀ᵐ u : ℝ ∂volume, U ∩ f ⁻¹' {u} = R ∩ f ⁻¹' {u}) ∧
      (∀ u, (slice u).restrict (U ∩ f ⁻¹' {u}) = slice u) ∧
      ∀ w : Plane → ℝ≥0∞, Measurable w →
        Measurable (fun u ↦ ∫⁻ x in U ∩ f ⁻¹' {u}, w x ∂slice u) ∧
        (∫⁻ x in U, w x * ENNReal.ofReal ‖Huisken1990.chartGradient F frame f x‖
          ∂volume.withDensity (coareaAreaDensity F U)) =
          ∫⁻ u : ℝ, ∫⁻ x in U ∩ f ⁻¹' {u}, w x ∂slice u := by
  let R := {z ∈ U | fderiv ℝ f z ≠ 0}
  have hRU : R ⊆ U := fun x hx ↦ hx.1
  obtain ⟨e, p, slice, hCover, hChart, hArc, hSupport, hCoarea⟩ :=
    exists_lintegral_coarea_regular_planar F hU hF hImm f (hf.of_le (by norm_num))
  have hR : MeasurableSet R := by
    rw [show R = ⋃ i, (e i).source from hCover.symm]
    exact MeasurableSet.iUnion fun i ↦ (e i).open_source.measurableSet
  have hN := volume_image_critical_points_eq_zero_of_contDiffOn hU hf
  have hReg : ∀ᵐ u : ℝ ∂volume, U ∩ f ⁻¹' {u} = R ∩ f ⁻¹' {u} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with u hu
    refine Set.Subset.antisymm ?_ (inter_subset_inter_left _ hRU)
    intro x hx
    refine ⟨⟨hx.1, ?_⟩, hx.2⟩
    intro hdx
    exact hu ⟨x, ⟨hx.1, hdx⟩, mem_singleton_iff.mp hx.2⟩
  have hSupportU (u : ℝ) : (slice u).restrict (U ∩ f ⁻¹' {u}) = slice u := by
    exact le_antisymm Measure.restrict_le_self
      ((hSupport u).ge.trans (Measure.restrict_mono (inter_subset_inter_left _ hRU) le_rfl))
  refine ⟨e, p, slice, hCover, hChart, hArc, hReg, hSupportU, ?_⟩
  intro w hw
  obtain ⟨hMeas, hEq⟩ := hCoarea w hw
  have hRestrict (u : ℝ) : (slice u).restrict R = slice u := by
    exact le_antisymm Measure.restrict_le_self
      ((hSupport u).ge.trans (Measure.restrict_mono inter_subset_left le_rfl))
  have hRewrite (u : ℝ) :
      (∫⁻ x in U ∩ f ⁻¹' {u}, w x ∂slice u) = ∫⁻ x in R, w x ∂slice u := by
    rw [hSupportU, hRestrict]
  simp_rw [hRewrite]
  refine ⟨hMeas, ?_⟩
  rw [← hEq]
  have hSplit := congrArg (fun S : Set Plane ↦
    ∫⁻ x in S, w x * ENNReal.ofReal ‖Huisken1990.chartGradient F frame f x‖
      ∂volume.withDensity (coareaAreaDensity F U)) (union_sdiff_cancel hRU).symm
  rw [hSplit, lintegral_union (hU.measurableSet.diff hR) disjoint_sdiff_right]
  have hZero : (∫⁻ x in U \ R, w x * ENNReal.ofReal ‖Huisken1990.chartGradient F frame f x‖
      ∂volume.withDensity (coareaAreaDensity F U)) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (hU.measurableSet.diff hR)] with x hx
    have hdx : fderiv ℝ f x = 0 := by
      by_contra hne
      exact hx.2 ⟨hx.1, hne⟩
    simp only [Huisken1990.chartGradient, hdx, zero_apply, zero_smul,
      Finset.sum_const_zero, norm_zero, ENNReal.ofReal_zero, mul_zero, Pi.zero_apply]
  rw [hZero, add_zero]

end LeanGeometry.Ilmanen1995
