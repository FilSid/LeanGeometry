module

public import LeanGeometry.Ilmanen1995.LowDefectSurfaceSlice
import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Support

/-! # Countably many compact planar Lipschitz pieces of an immersed slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set Filter TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff NNReal ENNReal Topology

local notation "Plane" => ℝ × ℝ

/-- The position image of a proper immersed surface slice is the union
of countably many Lipschitz images of compact planar balls. Each map is
the actual position through a native chart inverse, and each closed
ball is wholly contained in that chart target. -/
public theorem exists_countable_lipschitz_image_cover
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : ProperImmersedSurfaceSlice M E) :
    ∃ (ι : Type) (_ : Countable ι) (chart : ι → ℕ) (center : ι → Plane) (radius : ι → ℝ)
        (K : ι → ℝ≥0),
      (∀ j, 0 < radius j ∧ Metric.closedBall (center j) (radius j) ⊆ (S.charts (chart j)).target ∧
        LipschitzOnWith (K j) (S.position ∘ S.inverse (chart j))
          (Metric.closedBall (center j) (radius j))) ∧
      (⋃ j, (S.position ∘ S.inverse (chart j)) '' Metric.closedBall (center j) (radius j)) =
        range S.position := by
  classical
  let T (i : ℕ) := (S.charts i).target
  let F (i : ℕ) := S.position ∘ S.inverse i
  have hLocal (i : ℕ) (z : T i) :
      ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ Metric.closedBall (z : Plane) r ⊆ T i ∧
        LipschitzOnWith K (F i) (Metric.closedBall (z : Plane) r) := by
    have hT : T i ∈ 𝓝 (z : Plane) := (S.charts i).open_target.mem_nhds z.property
    have hC : ContDiffAt ℝ 1 (F i) z :=
      ((S.smooth i).contDiffAt hT).of_le (by norm_num)
    obtain ⟨K, U, hU, hLip⟩ := hC.exists_lipschitzOnWith
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hU)
    have hSmall : Metric.closedBall (z : Plane) (d / 2) ⊆ T i ∩ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    exact ⟨d / 2, K, by positivity, hSmall.trans inter_subset_left,
      hLip.mono (hSmall.trans inter_subset_right)⟩
  choose r K hr hTarget hLip using hLocal
  let W (i : ℕ) (z : T i) := (Subtype.val : T i → Plane) ⁻¹' Metric.closedBall (z : Plane) (r i z)
  have hW (i : ℕ) (z : T i) : W i z ∈ 𝓝 z :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (hr i z))
  choose A hA hCover using fun i ↦ TopologicalSpace.countable_cover_nhds (hW i)
  let J := Σ i : ℕ, A i
  let (i : ℕ) : Countable (A i) := hA i
  refine ⟨J, inferInstance, Sigma.fst, fun j ↦ j.2.1.1, fun j ↦ r j.1 j.2.1,
    fun j ↦ K j.1 j.2.1, fun j ↦ ⟨hr j.1 j.2.1, hTarget j.1 j.2.1, hLip j.1 j.2.1⟩, ?_⟩
  apply Subset.antisymm
  · exact iUnion_subset fun _ ↦ by
      rintro _ ⟨v, _, rfl⟩
      exact mem_range_self _
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, hxi⟩ := S.cover x
    let v : T i := ⟨S.charts i x, (S.charts i).map_source hxi⟩
    have hv : v ∈ ⋃ z ∈ A i, W i z := (hCover i).symm ▸ mem_univ v
    obtain ⟨z, hz, hvz⟩ := mem_iUnion₂.mp hv
    have hinv : S.inverse i v = x :=
      (S.inverse_eq i v.2).trans ((S.charts i).left_inv hxi)
    exact mem_iUnion.mpr ⟨⟨i, ⟨z, hz⟩⟩, v, hvz, congrArg S.position hinv⟩

/-- The support of the actual pushed-forward chartwise area equals the
whole position image. Properness gives closedness of the image, and the
positive Gram density gives positive measure in every neighborhood of
every image point. -/
public theorem support_position_area_eq_range
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : ProperImmersedSurfaceSlice M E) :
    (S.area.map S.position).support = range S.position := by
  have hMeas := S.proper.continuous.measurable
  have hClosed := S.proper.isClosed_range
  apply Subset.antisymm
  · apply support_subset_of_isClosed hClosed
    rw [mem_ae_iff, map_apply hMeas hClosed.measurableSet.compl]
    have hEmpty : S.position ⁻¹' (range S.position)ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (mem_range_self x)
    rw [hEmpty, measure_empty]
  · rintro _ ⟨x, rfl⟩
    rw [mem_support_iff_forall]
    intro W hW
    obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hW
    refine lt_of_lt_of_le ?_ (measure_mono hUW)
    rw [map_apply hMeas hU.measurableSet]
    obtain ⟨i, hxi⟩ := S.cover x
    let e := S.charts i
    let D := coareaAreaDensity (S.position ∘ S.inverse i) e.target
    let V := e.target ∩ e.symm ⁻¹' (S.position ⁻¹' U)
    have hV : IsOpen V := e.isOpen_inter_preimage_symm (hU.preimage S.proper.continuous)
    have hxV : e x ∈ V := ⟨e.map_source hxi, by
      change S.position (e.symm (e x)) ∈ U
      rwa [e.left_inv hxi]⟩
    have hVpos : (0 : ℝ≥0∞) < volume V := hV.measure_pos volume ⟨e x, hxV⟩
    have hVsub : V ⊆ S.inverse i ⁻¹' (S.position ⁻¹' U) := by
      intro z hz
      change S.position (S.inverse i z) ∈ U
      rw [S.inverse_eq i hz.1]
      exact hz.2
    have hD : Measurable D :=
      measurable_coareaAreaDensity e.open_target ((S.smooth i).of_le (by norm_num))
    have hDpos (z : Plane) (hz : z ∈ V) : 0 < D z := by
      rw [show D = coareaAreaDensity (S.position ∘ S.inverse i) e.target from rfl,
        coareaAreaDensity, indicator_of_mem hz.1, ENNReal.ofReal_pos,
        LeanGeometry.Huisken1990.surfaceDensity]
      exact Real.sqrt_pos.2 (Matrix.posDef_gram_of_linearIndependent (S.frameIndependent i z hz.1)).det_pos
    have hMass : 0 < (volume.withDensity D) V := by
      rw [withDensity_apply D hV.measurableSet]
      by_contra! h
      have hNull := (lintegral_eq_zero_iff hD).mp (nonpos_iff_eq_zero.mp h)
      have hFalse : ∀ᵐ z ∂volume.restrict V, False := by
        filter_upwards [hNull, ae_restrict_mem hV.measurableSet] with z hz hzV
        exact (hDpos z hzV).ne' hz
      rw [ae_iff] at hFalse
      exact hVpos.ne' (by simpa using hFalse)
    have hChartMass : 0 < (S.area.restrict e.source) (S.position ⁻¹' U) := by
      rw [S.area_chart i, map_apply (S.inverseMeasurable i) (hMeas hU.measurableSet)]
      exact hMass.trans_le (measure_mono hVsub)
    exact hChartMass.trans_le (restrict_le_self _)

/-- The mass support of the native surface varifold is the same closed
position image covered by the countable planar Lipschitz pieces. -/
public theorem support_surfaceVarifoldMass_eq_range
    {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (S : ProperImmersedSurfaceSlice M E) :
    (surfaceVarifoldMass S.varifold).support = range S.position := by
  rw [S.surfaceVarifoldMass_eq, S.support_position_area_eq_range]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
