module

public import LeanGeometry.Ilmanen1995.MaterialFinalFaces
public import LeanGeometry.Ilmanen1995.RegularBallSlitEndpoints

/-! # Components and physical frontiers of the actual fully cut ball -/

namespace LeanGeometry.Ilmanen1995

open Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The open material region after cutting agrees with the complement of the
whole physical graph in the ball. The coordinate circles outside the ball
are kept in the graph but do not acquire a material face on that account. -/
public theorem finalRegion_eq_ball_sdiff_full_graph (F : MaterialFaceSlitFamily U) :
    F.finalRegion = S.position ⁻¹' Metric.ball y r \ (D.graph ∪ ⋃ d : F.Cut, F.path d '' I) := by
  rw [MaterialFaceSlitFamily.finalRegion, sdiff_sdiff]

omit [T2Space M] in
/-- The compact physical frontier consists of precisely the portion of the
whole graph in the closure of the original open region. -/
public theorem frontier_finalRegion_eq_full_graph_inter (hr : 0 ≤ r) (F : MaterialFaceSlitFamily U) :
    frontier F.finalRegion = closure U ∩ (D.graph ∪ ⋃ d : F.Cut, F.path d '' I) := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let B := S.position ⁻¹' Metric.ball y r
  let G := D.graph ∪ ⋃ d : F.Cut, F.path d '' I
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  rw [(F.isOpen_finalRegion hU).frontier_eq, F.closure_finalRegion hU,
    D.finalRegion_eq_ball_sdiff_full_graph F]
  change closure U \ (B \ G) = closure U ∩ G
  refine subset_antisymm ?_ (fun _ ⟨h,hG⟩ ↦ ⟨h,fun hB ↦ hB.2 hG⟩)
  intro x hx
  refine ⟨hx.1,?_⟩
  by_cases hxB : x ∈ B
  · exact not_not.mp fun h ↦ hx.2 ⟨hxB,h⟩
  · have hFrontier : x ∈ frontier U := hU.frontier_eq.symm ▸ ⟨hx.1,fun h ↦ hxB h.1⟩
    exact Or.inl (D.frontier_open_faces_subset_graph hr hFrontier)

omit [T2Space M] in
/-- The physical frontier of the final region is compact in the material
surface, using properness of the immersion on the closed ball. -/
public theorem isCompact_frontier_finalRegion (F : MaterialFaceSlitFamily U) :
    IsCompact (frontier F.finalRegion) := by
  have hK : IsCompact (S.position ⁻¹' Metric.closedBall y r) :=
    S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hClosed : IsClosed (S.position ⁻¹' Metric.closedBall y r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  exact hK.of_isClosed_subset isClosed_frontier <| frontier_subset_closure.trans
    (hClosed.closure_subset_iff.mpr ((show F.finalRegion ⊆ U from sdiff_subset).trans
      (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall))))

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- Every physical frontier point of a selected final face has one of the
actual local sources: a point of its original frontier, or a point of
exactly one open slit inside that original face. The second kind may also
be an endpoint of one or more later cuts. -/
public theorem frontier_finalFace_cases (hr : 0 ≤ r) (F : MaterialFaceSlitFamily U)
    (f : ConnectedComponents ↥U) {x : M} (hx : x ∈ frontier (F.finalFace f)) :
    let C := connectedComponentIn U (F.representative f).val
    (x ∈ frontier C ∧ x ∈ D.graph) ∨
      (x ∈ C ∧ ∃! j : Fin (F.cuts f).length, x ∈ F.path ⟨f,j⟩ '' I°) := by
  intro C
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen C := hU.connectedComponentIn
  rw [F.frontier_finalFace f hC] at hx
  have hFrontier : frontier C ⊆ D.graph := by
    intro z hz
    by_cases hzB : z ∈ S.position ⁻¹' Metric.ball y r
    · exact frontier_connectedComponentIn_sdiff_inter_subset
        (Metric.isOpen_ball.preimage S.proper.continuous) D.isClosed_graph (F.representative f).val ⟨hz,hzB⟩
    · have hzU : z ∈ closure U := closure_mono (connectedComponentIn_subset _ _)
        (frontier_subset_closure hz)
      exact D.frontier_open_faces_subset_graph hr (hU.frontier_eq.symm ▸ ⟨hzU,fun h ↦ hzB h.1⟩)
  rcases hx with hx | hx
  · exact Or.inl ⟨hx,hFrontier hx⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  by_cases hxU : x ∈ U
  · have hxC : x ∈ C := F.slit_inter_original_face ⟨f,j⟩ ⟨hj,hxU⟩
    obtain ⟨d,hd,hUnique⟩ := F.existsUnique_open_path_of_mem_slitCarrier hU hxU
      (mem_iUnion.mpr ⟨⟨f,j⟩,hj⟩)
    have heq : d.1 = f := by
      by_contra hne
      exact disjoint_left.mp (F.disjoint_open_path_closed_path_of_face_ne hne) hd hj
    rcases d with ⟨g,k⟩
    change g = f at heq
    subst g
    exact Or.inr ⟨hxC,k,hd,fun l hl ↦ eq_of_heq (Sigma.mk.inj_iff.mp (hUnique ⟨f,l⟩ hl)).2⟩
  · have hxC : x ∈ frontier C := hC.frontier_eq.symm ▸
      ⟨F.closed_path_subset_face_closure ⟨f,j⟩ hj,fun h ↦ hxU (connectedComponentIn_subset _ _ h)⟩
    exact Or.inl ⟨hxC,hFrontier hxC⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
