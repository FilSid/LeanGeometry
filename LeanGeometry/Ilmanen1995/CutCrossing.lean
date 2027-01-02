module

public import LeanGeometry.Ilmanen1995.SheetCrossing
public import LeanGeometry.Ilmanen1995.EmbeddedRegularLocusClosure
import all LeanGeometry.Ilmanen1995.CountableSheetContact
import all LeanGeometry.Ilmanen1995.BallHypersurfaceSeparation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Crossing or common patch on a cut of a proper immersed slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The entire image of a material surface slice has zero ambient volume
in dimension greater than two. -/
public theorem ProperImmersedSurfaceSlice.volume_range_position
    (hdim : 2 < Module.finrank ℝ E) (S : ProperImmersedSurfaceSlice M E) :
    (volume : Measure E) (range S.position) = 0 := by
  have hcover : range S.position ⊆ ⋃ i, (S.position ∘ S.inverse i) '' (S.charts i).target := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := S.cover x
    have hix := (S.charts i).map_source hi
    exact mem_iUnion.mpr ⟨i, S.charts i x, hix, by
      rw [comp_apply, S.inverse_eq i hix, (S.charts i).left_inv hi]⟩
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  refine measure_mono_null hcover (measure_iUnion_null fun i ↦ ?_)
  have hf := (S.smooth i).differentiableOn (by decide)
  have hdim' : (Module.finrank ℝ Plane : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (show Module.finrank ℝ Plane < Module.finrank ℝ E by simpa using hdim)
  have hz := hf.hausdorffMeasure_image_eq_zero (Nat.cast_nonneg (Module.finrank ℝ E))
    (by rw [Real.hausdorffMeasure_of_finrank_lt hdim']; rfl)
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hz, smul_zero]

omit [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem dense_connected_image_sdiff_countable
    {A : Set M} (ho : IsOpen A) (ha : IsConnected A) {f : M → E}
    (hf : Continuous f) (hinj : InjOn f A) {D : Set E} (hd : D.Countable) :
    IsConnected (f '' A \ D) ∧ f '' A ⊆ closure (f '' A \ D) := by
  have hdim : 1 < Module.finrank ℝ Plane := by simp
  refine ⟨connected_punctured_image hdim hd ho ha hf.continuousOn hinj, ?_⟩
  have hcount : (A ∩ f ⁻¹' D).Countable :=
    MapsTo.countable_of_injOn (f := f) (fun _ h ↦ h.2) (hinj.mono inter_subset_left) hd
  rintro _ ⟨x, hx, rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨V, _, hv, ⟨z, hz, hnd⟩, _⟩ := exists_connected_deleted_nhd hdim hcount
    (inter_mem (ho.mem_nhds hx) (hf.continuousAt.preimage_mem_nhds hu))
  exact ⟨f z, (hv hz).2, ⟨z, (hv hz).1, rfl⟩, fun h ↦ hnd ⟨(hv hz).1, h⟩⟩

variable [IsManifold IP ∞ M]

omit [MeasurableSpace M] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth immersion injective on the compact closure of the patch has
two connected local sides at each interior point. -/
public theorem hasLocalSheetSides_of_immersion
    (hdim : Module.finrank ℝ E = 3) {B : Set E} (hoB : IsOpen B)
    {f : M → E} (hf : ContMDiff IP 𝓘(ℝ, E) 2 f)
    {K : Set M} (hi : InjOn f K) (hK : IsCompact K) {A : Set M} (ho : IsOpen A)
    (ha : A ⊆ K) (hb : MapsTo f A B)
    (himm : ∀ x ∈ A, Injective (mfderiv IP 𝓘(ℝ, E) f x)) :
    HasLocalSheetSides B (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨W, U, V, hw, _, _, hxw, _, hu, hv, _, _, he, _, _, hboth⟩ :=
    exists_local_two_sided_cylinder hdim hoB hf hi hK ho ha (fun _ h ↦ hb h) himm hx
  refine ⟨W, hw.mem_nhds hxw, U, V, hu.2, hv.2, ?_, ?_, he.subset, ?_⟩
  · rw [he]
    exact subset_union_left
  · rw [he]
    exact subset_union_right
  · rintro _ ⟨hw', y, hy, rfl⟩
    exact hboth y hy hw'

omit [IsManifold IP ∞ M] in
/-- If all four quadrants have positive volume on a single common cut,
there is either an open patch of coincident sheets or uncountably many
contacts at which a sheet enters both open sides of the other. -/
public theorem common_patch_or_uncountable_crossings
    (hdim : Module.finrank ℝ E = 3) (S : ProperImmersedSurfaceSlice M E)
    {B P Q : Set E} (hB : IsPreconnected B)
    {A C : Set M} (hoA : IsOpen A) (hoC : IsOpen C)
    (ha : IsConnected A) (hc : IsConnected C)
    (hiA : InjOn S.position A) (hiC : InjOn S.position C)
    (hP : B ∩ frontier P = S.position '' A) (hQ : B ∩ frontier Q = S.position '' C)
    (hsides : HasLocalSheetSides B (S.position '' A))
    (hpos : ∀ i j, 0 < (volume : Measure E) (B ∩ (sheetSide P i ∩ sheetSide Q j))) :
    (∃ U, IsOpen U ∧ (U ∩ S.position '' A).Nonempty ∧ U ∩ S.position '' A ⊆ S.position '' C) ∨
    (∃ U, IsOpen U ∧ (U ∩ S.position '' C).Nonempty ∧ U ∩ S.position '' C ⊆ S.position '' A) ∨
    ¬ (sheetCrossings (S.position '' A) Q ∪ sheetCrossings (S.position '' C) P).Countable := by
  have htail {X Y : Set E}
      (hn : ¬ ∃ U, IsOpen U ∧ (U ∩ X).Nonempty ∧ U ∩ X ⊆ Y) : X ⊆ closure (X \ Y) := by
    intro x hx
    by_contra h
    exact hn ⟨_, isClosed_closure.isOpen_compl, ⟨x, h, hx⟩, fun _ hy ↦ by_contra fun hn' ↦
      hy.1 (subset_closure ⟨hy.2, hn'⟩)⟩
  refine or_iff_not_imp_left.mpr fun hnA ↦ or_iff_not_imp_left.mpr fun hnC hcount ↦ ?_
  obtain ⟨ha', hdA⟩ := dense_connected_image_sdiff_countable hoA ha S.proper.continuous
    hiA (hcount.mono subset_union_left)
  obtain ⟨hc', hdC⟩ := dense_connected_image_sdiff_countable hoC hc S.proper.continuous
    hiC (hcount.mono subset_union_right)
  obtain ⟨i, j, hij⟩ := exists_sheetSide_inter_subset_of_no_crossing hB hP hQ hsides
    ha' hc'.2 sdiff_subset sdiff_subset hdA hdC disjoint_sdiff_left disjoint_sdiff_left
    (htail hnA) (htail hnC)
  exact (hpos i j).ne' (measure_mono_null (hij.trans (inter_subset_left.trans (image_subset_range _ _)))
    (S.volume_range_position (by omega)))

end LeanGeometry.Ilmanen1995
