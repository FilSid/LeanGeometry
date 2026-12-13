module

public import LeanGeometry.Ilmanen1995.RegularProductCharts

/-! # Local nullity of regular planar levels -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory Set
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

/-- A regular point has an open neighborhood on which the preimage of
any Lebesgue-null set of scalar values has measure zero for every measure
absolutely continuous with respect to planar volume. -/
public theorem exists_isOpen_measure_inter_preimage_eq_zero_of_null_of_fderiv_ne_zero
    {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {x : Plane} (hx : x ∈ U) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ {N : Set ℝ}, volume N = 0 →
        ∀ {μ : Measure Plane}, μ ≪ volume → μ (W ∩ g ⁻¹' N) = 0 := by
  have hOne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  obtain ⟨e, hxSource, hSource, _, _, _⟩ := exists_regular_product_chart hOne hU hg hx hreg
  refine ⟨e.source, e.open_source, hxSource, fun z hz ↦ (hSource hz).1, ?_⟩
  intro N hN μ hμ
  exact measure_mono_null (inter_subset_inter_left _ hSource)
    (measure_regular_preimage_eq_zero_of_null hOne hU hg hN hμ)

/-- A planar level has zero Lebesgue area in an open neighborhood of
any point where the scalar differential is nonzero. -/
public theorem exists_isOpen_volume_inter_level_eq_zero_of_fderiv_ne_zero
    {U : Set Plane} (hU : IsOpen U) {g : Plane → ℝ} (hg : ContDiffOn ℝ 1 g U)
    {x : Plane} (hx : x ∈ U) (hreg : fderiv ℝ g x ≠ 0) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ volume (W ∩ g ⁻¹' {g x}) = 0 := by
  obtain ⟨W, hW, hxW, hWU, hNull⟩ :=
    exists_isOpen_measure_inter_preimage_eq_zero_of_null_of_fderiv_ne_zero hU hg hx hreg
  exact ⟨W, hW, hxW, hWU, hNull (by simp) Measure.AbsolutelyContinuous.rfl⟩

end LeanGeometry.Ilmanen1995
