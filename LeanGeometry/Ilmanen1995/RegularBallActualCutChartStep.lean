module

public import LeanGeometry.Ilmanen1995.CrosscutBoundarySpliceComparison
public import LeanGeometry.Ilmanen1995.MaterialPrefixFaceFrontier

/-! # The actual material step in its chosen planar chart -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open AffineMap Set Topology

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- The chart image of the next actual material face is the preceding
one with exactly the prescribed closed segment removed. Its two tips are
the original ordered endpoints of that proper planar cut. -/
public theorem actual_cut_chart_step (hr : 0 ≤ r)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (k : Fin (F.cuts f).length) :
    let A := F.prefixFace f k.val
    let B := F.prefixFace f (k.val+1)
    let chart := F.chart f
    let x := chart (F.path ⟨f,k⟩ 0)
    let z := chart (F.path ⟨f,k⟩ 1)
    ProperPlanarCrosscut (chart '' A) x z ∧ chart '' B = chart '' A \ segment ℝ x z ∧
      Finite (ConnectedComponents ↥(chart '' A)ᶜ) ∧
      IsOpen A ∧ closure A ⊆ chart.source ∧ IsCompact (closure A) ∧
      IsOpen B ∧ closure B ⊆ chart.source ∧ IsCompact (closure B) := by
  intro A B chart x z
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) M
  let C := connectedComponentIn U (F.representative f).val
  let a := ((F.cuts f)[k.val]).1
  let b := ((F.cuts f)[k.val]).2
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen C := hU.connectedComponentIn
  have ha : x = a := by
    change chart (chart.symm (lineMap a b (0 : ℝ))) = a
    rw [lineMap_apply_zero]
    exact chart.right_inv (F.segment_target f k (left_mem_segment ℝ _ _))
  have hb : z = b := by
    change chart (chart.symm (lineMap a b (1 : ℝ))) = b
    rw [lineMap_apply_one]
    exact chart.right_inv (F.segment_target f k (right_mem_segment ℝ _ _))
  have hA : chart '' A = planarCrosscutDomain (chart '' C) ((F.cuts f).take k.val) :=
    F.chart_image_materialCutPrefix f k.val
  have hChain : ProperPlanarCrosscutChain (chart '' C)
      ((F.cuts f).take k.val ++ (a,b) :: (F.cuts f).drop (k.val+1)) := by
    have hList : (F.cuts f).take k.val ++ (a,b) :: (F.cuts f).drop (k.val+1) = F.cuts f := by
      calc
        _ = (F.cuts f).take k.val ++ (F.cuts f).drop k.val :=
          congrArg ((F.cuts f).take k.val ++ ·) (List.drop_eq_getElem_cons k.isLt).symm
        _ = F.cuts f := List.take_append_drop _ _
    exact hList.symm ▸ F.chain f
  have hCut : ProperPlanarCrosscut (chart '' A) x z := by
    rw [hA,ha,hb]
    exact hChain.at_step
  let path := F.path ⟨f,k⟩ '' (Icc (0 : ℝ) 1)
  have hPath : chart '' path = segment ℝ x z := by
    change chart '' (F.path ⟨f,k⟩ '' Icc (0 : ℝ) 1) = _
    rw [ha,hb,F.image_closed_path,image_image]
    exact (show EqOn (chart ∘ chart.symm) id (segment ℝ a b)
      from fun w hw ↦ chart.right_inv (F.segment_target f k hw)).image_eq.trans (image_id _)
  have hAS : A ⊆ chart.source := sdiff_subset.trans (subset_closure.trans (F.closure_source f))
  have hPS : path ⊆ chart.source := (F.closed_path_subset_face_closure ⟨f,k⟩).trans (F.closure_source f)
  have hImage : chart '' B = chart '' A \ segment ℝ x z := by
    change chart '' (F.prefixFace f (k.val+1)) = _
    rw [F.prefixFace_succ_eq_sdiff f k,← hPath]
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      refine ⟨⟨u,hu.1,rfl⟩,?_⟩
      rintro ⟨v,hv,he⟩
      exact hu.2 (chart.injOn (hPS hv) (hAS hu.1) he ▸ hv)
    · rintro _ ⟨⟨u,hu,rfl⟩,hv⟩
      exact ⟨u,⟨hu,fun h ↦ hv (mem_image_of_mem chart h)⟩,rfl⟩
  have hK (t : ℕ) : IsCompact (closure (F.prefixFace f t)) := by
    rw [F.closure_prefixFace f t hC,← F.closure_finalFace f hC]
    exact D.isCompact_closure_finalFace F f
  have hS (t : ℕ) : closure (F.prefixFace f t) ⊆ chart.source :=
    (closure_mono sdiff_subset).trans (F.closure_source f)
  exact ⟨hCut,hImage,hA.symm ▸ ((D.complement_components_at_cut_prefix hr F f).2 k.val k.isLt.le).1,
    F.isOpen_prefixFace f hU _,hS _,hK _,F.isOpen_prefixFace f hU _,hS _,hK _⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
