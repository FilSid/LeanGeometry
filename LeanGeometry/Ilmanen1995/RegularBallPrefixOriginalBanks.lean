module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixCrossingGeometry
public import LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis

/-! # Centered banks on the original frontier at any prefix -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff Classical

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))

include j hCharts hMin in
omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A smooth point on an original edge has one bank before its own
slit starts, and two banks at every prefix retaining that slit. An
attachment in a different face has no effect on this statement. -/
public theorem exists_centered_prefixFace_banks_of_one_active_score (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (f : ConnectedComponents ↥U) (depth : ℕ)
    {x : M} (hx : x ∈ closure (connectedComponentIn U (F.representative f).val))
    (i : Option (Fin D.n)) (hi : D.score i x = 0) (hOnly : ∀ k, k ≠ i → D.score k x ≠ 0) :
    Nonempty (MaterialCenteredBankFamily (F.prefixFace f depth) x
      (if x ∈ F.prefixClosedSlits f depth then Bool else Unit)) := by
  classical
  by_cases hp : x ∈ F.prefixClosedSlits f depth
  · rw [ite_eq_left hp]
    obtain ⟨k,hk⟩ := mem_iUnion.mp hp
    have hkAll : x ∈ F.closedFaceSlits f := mem_iUnion.mpr ⟨k.val,hk⟩
    have hxGraph : x ∈ D.graph := mem_iUnion.mpr ⟨i,hi⟩
    obtain ⟨z,w,hDir,hz⟩ := D.slit_hit_parameters F f k.val hk hxGraph
    let T := ⋃ d : {d : Fin (F.cuts f).length // d ≠ k.val}, F.path ⟨f,d.val⟩ '' I
    have hT : IsClosed T := isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩
    have hxT : x ∉ T := by
      intro h
      obtain ⟨d,hd⟩ := mem_iUnion.mp h
      exact (D.material_original_endpoint_not_mem_other_closed_slit F f (j f) (hCharts f)
        (hMin f) k.val hDir (hz.symm ▸ hxGraph) d.val d.property) (hz ▸ hd)
    obtain ⟨B⟩ : Nonempty (MaterialCenteredBankFamily (F.finalFace f) x Bool) := by
      simpa only [ite_eq_left hkAll] using
        D.exists_centered_finalFace_banks_of_one_active_score hr hC2 F f (j f) (hCharts f)
          (hMin f) hx i hi hOnly
    obtain ⟨B',hB',_⟩ := B.exists_restrict hT.isOpen_compl hxT
    have hSame : B'.banks.window ∩ F.finalFace f = B'.banks.window ∩ F.prefixFace f depth := by
      refine subset_antisymm (inter_subset_inter_right _ (F.finalFace_subset_prefixFace f depth)) ?_
      rintro a ⟨ha,haP⟩
      refine ⟨ha,haP.1,?_⟩
      intro hHit
      obtain ⟨d,hd⟩ := mem_iUnion.mp hHit
      by_cases he : d = k.val
      · exact haP.2 (mem_iUnion.mpr ⟨k,he ▸ hd⟩)
      · exact (hB' ha).1 (mem_iUnion.mpr ⟨⟨d,he⟩,hd⟩)
    exact ⟨B'.changeFace hSame⟩
  · rw [ite_eq_right hp]
    have hxJ : x ∈ (S.charts (j f)).source := by
      have h := F.closure_source f hx
      rwa [hCharts f,materialComplexChart_source] at h
    obtain ⟨B,_⟩ := D.exists_prefix_unmarkedVertexBankChart hr F f depth (j f) i
      (hC2 i (j f)) hx hxJ hi hOnly hp
    have h0 : (0 : ℝ) ∈ Ioo (-B.radius) B.radius :=
      ⟨neg_neg_of_pos B.radius_pos,B.radius_pos⟩
    have hBank := (congrArg (fun q : M ↦ q ∈ B.window ∩ D.graph ∩ closure B.shore) B.center).mp
      (B.axis_mem_window_graph_closure_shore h0)
    exact ⟨B.centeredAt hBank.1.1 hBank.2⟩

include j hCharts hMin in
/-- Every point on the actual original frontier of the selected
material face has a centered finite bank family at every prefix.
This covers native smooth edges with or without an active slit, and
all original transverse crossings. -/
public theorem exists_centered_prefixFace_banks_of_original_frontier (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (f : ConnectedComponents ↥U) (depth : ℕ) {x : M}
    (hx : x ∈ frontier (connectedComponentIn U (F.representative f).val)) :
    ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.prefixFace f depth) x ι) := by
  classical
  rcases D.active_scores_of_mem_face_frontier hr hx with ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
  · let ι := if x ∈ F.prefixClosedSlits f depth then Bool else Unit
    have hι : Finite ι := by
      dsimp [ι]
      split <;> infer_instance
    exact ⟨ι,hι,D.exists_centered_prefixFace_banks_of_one_active_score F j hCharts hMin
      hr hC2 f depth (frontier_subset_closure hx) i hi hOnly⟩
  · obtain ⟨P,hP⟩ := D.exists_prefixCrossingBanks hr F j hCharts hMin hC2 hik hi hk
    obtain ⟨B,_⟩ := hP f depth
    exact ⟨P.CrossingBankLabel f,inferInstance,⟨B⟩⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
