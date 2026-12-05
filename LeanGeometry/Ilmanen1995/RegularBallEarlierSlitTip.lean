module

public import LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

/-! # Every off-graph cut tip is interior to an earlier physical slit -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Set

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

/-- At a tip off the original graph, take the least earlier cut through
the same physical point. If that point were its endpoint, the actual
endpoint dichotomy would give an even earlier cut. Hence the chosen
old segment meets the new tip in its open part. This handles repeated
attachments at the same material point. -/
public theorem slit_tip_in_earlier_openSegment_of_off_graph
    {M E : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
    (D : RegularBallCoordinateArrangement S y r) (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
    (k : Fin (F.cuts f).length) (b : Bool)
    (hOff : F.path ⟨f,k⟩ (if b then 1 else 0) ∉ D.graph) :
    ∃ j : Fin (F.cuts f).length, j < k ∧
      (if b then ((F.cuts f)[k.val]).2 else ((F.cuts f)[k.val]).1) ∈
        openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2 := by
  let x := F.path ⟨f,k⟩ (if b then 1 else 0)
  have hx : ∃ j : Fin (F.cuts f).length, j < k ∧ x ∈ F.path ⟨f,j⟩ '' I :=
    (D.slit_endpoint_on_graph_or_earlier_path hr F ⟨f,k⟩ b).resolve_left hOff
  let P (i : ℕ) := ∃ j : Fin (F.cuts f).length, j.val = i ∧ j < k ∧ x ∈ F.path ⟨f,j⟩ '' I
  have hP : ∃ i, P i := by
    obtain ⟨j,hjk,hj⟩ := hx
    exact ⟨j.val,j,rfl,hjk,hj⟩
  classical
  obtain ⟨j,hj,hjk,t,ht,hte⟩ := Nat.find_spec hP
  have hNotTip (s : Bool) : t ≠ (if s then 1 else 0) := by
    intro he
    have hjx : F.path ⟨f,j⟩ (if s then 1 else 0) = x := he ▸ hte
    obtain ⟨i,hij,hi⟩ :=
      (D.slit_endpoint_on_graph_or_earlier_path hr F ⟨f,j⟩ s).resolve_left (hjx.symm ▸ hOff)
    exact (Nat.find_min hP (hj ▸ hij) ⟨i,rfl,hij.trans hjk,hjx ▸ hi⟩).elim
  have htOpen : t ∈ I° :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm (hNotTip false)),lt_of_le_of_ne ht.2 (hNotTip true)⟩
  have hJ : lineMap ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2 t ∈
      openSegment ℝ ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2 := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨t,htOpen,rfl⟩
  have hChartJ : F.chart f x = lineMap ((F.cuts f)[j.val]).1 ((F.cuts f)[j.val]).2 t :=
    (congrArg (F.chart f) hte).symm.trans
      ((F.chart f).right_inv (F.segment_target f j (openSegment_subset_segment ℝ _ _ hJ)))
  have hChartK : F.chart f x = if b then ((F.cuts f)[k.val]).2 else ((F.cuts f)[k.val]).1 := by
    cases b
    · change F.chart f ((F.chart f).symm (lineMap _ _ (0 : ℝ))) = _
      rw [lineMap_apply_zero]
      exact (F.chart f).right_inv (F.segment_target f k (left_mem_segment ℝ _ _))
    · change F.chart f ((F.chart f).symm (lineMap _ _ (1 : ℝ))) = _
      rw [lineMap_apply_one]
      exact (F.chart f).right_inv (F.segment_target f k (right_mem_segment ℝ _ _))
  exact ⟨j,hjk,hChartK ▸ (hChartJ.symm ▸ hJ)⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
