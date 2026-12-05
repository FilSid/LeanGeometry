module

public import LeanGeometry.Ilmanen1995.RegularBallFinalFaces
import Mathlib.Topology.Connected.Clopen

/-! # Whole material components retained by a radial cut -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "Plane" => ℝ × ℝ

namespace ProperImmersedSurfaceSlice

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S : ProperImmersedSurfaceSlice M E)

/-- If the material level is empty, the open and closed material cuts
coincide. This does not assert that the cut itself is empty. -/
public theorem preimage_ball_eq_preimage_closedBall_of_no_sphere
    (y : E) (r : ℝ) (hS : S.position ⁻¹' Metric.sphere y r = ∅) :
    S.position ⁻¹' Metric.ball y r = S.position ⁻¹' Metric.closedBall y r := by
  calc
    S.position ⁻¹' Metric.ball y r =
        S.position ⁻¹' (Metric.closedBall y r \ Metric.sphere y r) := by
          rw [Metric.closedBall_sdiff_sphere]
    _ = S.position ⁻¹' Metric.closedBall y r := by
      rw [preimage_sdiff,hS,sdiff_empty]

/-- Empty material sphere yields a compact boundaryless topological
cut, which may contain entire components of the material surface. -/
public theorem isClopen_isCompact_ballCut_of_no_sphere [FiniteDimensional ℝ E]
    (y : E) (r : ℝ) (hS : S.position ⁻¹' Metric.sphere y r = ∅) :
    IsClopen (S.position ⁻¹' Metric.ball y r) ∧
      IsCompact (S.position ⁻¹' Metric.ball y r) ∧
        frontier (S.position ⁻¹' Metric.ball y r) = ∅ := by
  have hEq := S.preimage_ball_eq_preimage_closedBall_of_no_sphere y r hS
  have hOpen : IsOpen (S.position ⁻¹' Metric.ball y r) := Metric.isOpen_ball.preimage S.proper.continuous
  have hClosed : IsClosed (S.position ⁻¹' Metric.ball y r) :=
    hEq.symm ▸ Metric.isClosed_closedBall.preimage S.proper.continuous
  exact ⟨⟨hClosed,hOpen⟩,hEq.symm ▸ S.proper.isCompact_preimage (isCompact_closedBall y r),
    by rw [hClosed.frontier_eq,hOpen.interior_eq,Set.sdiff_self]⟩

/-- An ambient material component that meets the ball and misses its
sphere lies entirely in the open ball. Other ambient components may
still meet the same sphere. -/
public theorem connectedComponent_subset_preimage_ball_of_disjoint_sphere
    {y : E} {r : ℝ} {x : M} (hx : x ∈ S.position ⁻¹' Metric.ball y r)
    (hS : Disjoint (connectedComponent x) (S.position ⁻¹' Metric.sphere y r)) :
    connectedComponent x ⊆ S.position ⁻¹' Metric.ball y r := by
  intro v hv
  by_contra! hn
  let g (z : M) := dist (S.position z) y
  have hC : Continuous g := (S.proper.continuous.dist continuous_const)
  have hx' : g x < r := hx
  have hv' : r ≤ g v := le_of_not_gt hn
  obtain ⟨z,hz,hzg⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent hv hC.continuousOn (show r ∈ Icc (g x) (g v) from ⟨hx'.le,hv'⟩)
  exact disjoint_left.mp hS hz hzg

/-- An ambient component missed by the material sphere and retained by
the open cut is still the full connected component in that cut. It is
compact, and its ambient topological boundary is empty. -/
public theorem retained_connectedComponent_of_disjoint_sphere [FiniteDimensional ℝ E]
    {y : E} {r : ℝ} {x : M} (hx : x ∈ S.position ⁻¹' Metric.ball y r)
    (hS : Disjoint (connectedComponent x) (S.position ⁻¹' Metric.sphere y r)) :
    let K := S.position ⁻¹' Metric.ball y r
    connectedComponentIn K x = connectedComponent x ∧
      IsConnected (connectedComponentIn K x) ∧ IsCompact (connectedComponentIn K x) ∧
      IsClopen (connectedComponentIn K x) ∧ frontier (connectedComponentIn K x) = ∅ := by
  intro K
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hSub : connectedComponent x ⊆ K :=
    S.connectedComponent_subset_preimage_ball_of_disjoint_sphere hx hS
  have hEq : connectedComponentIn K x = connectedComponent x :=
    ((connectedComponentIn_mono x (subset_univ K)).trans (connectedComponentIn_univ x).subset).antisymm
      (isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hSub)
  have hC : IsClopen (connectedComponent x) := isClopen_connectedComponent
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact ⟨isConnected_connectedComponent,
    (S.proper.isCompact_preimage (isCompact_closedBall y r)).of_isClosed_subset hC.1
      (hSub.trans (preimage_mono Metric.ball_subset_closedBall)),hC,
    by rw [hC.1.frontier_eq,hC.2.interior_eq,Set.sdiff_self]⟩

end ProperImmersedSurfaceSlice

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

/-- A nonempty physical closed cut needs a covering disk and that
disk has a nonempty original score circle. -/
public theorem graph_nonempty_of_nonempty_closedBallCut
    (hK : (S.position ⁻¹' Metric.closedBall y r).Nonempty) : D.graph.Nonempty := by
  obtain ⟨x,hx⟩ := hK
  obtain ⟨i,_⟩ := mem_iUnion.mp (D.cover hx)
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x := D.center i) (r := D.radius i)).mpr
    (D.radius_pos i).le
  refine ⟨(materialComplexChart (S.charts (D.chartIndex i))).symm z,mem_iUnion.mpr ⟨some i,?_⟩⟩
  rw [D.circle i]
  exact mem_image_of_mem _ hz

/-- Emptiness of the index of all original graph curves forces the
closed material cut to be empty. This index includes auxiliary
coordinate circles as well as the material sphere components. -/
public theorem closedBallCut_eq_empty_of_empty_original_labels {ι : Type*} [IsEmpty ι]
    (α : ι → ℝ → M) (hOld : (⋃ i, α i '' unitInterval) = D.graph) :
    S.position ⁻¹' Metric.closedBall y r = ∅ := by
  by_contra hCut
  obtain ⟨x,hx⟩ := D.graph_nonempty_of_nonempty_closedBallCut (nonempty_iff_ne_empty.mpr hCut)
  rw [← hOld] at hx
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  exact isEmptyElim i

/-- The actual regular score levels cannot contain an open material
subset. This applies to all original circle cuts, including boundaries
of coordinate disks on a compact material component. -/
public theorem isNowhereDense_graph : IsNowhereDense D.graph := by
  apply IsNowhereDense.iUnion
  intro i
  refine (isClosed_eq (D.continuous_score i) continuous_const).isNowhereDense_iff.mpr ?_
  by_contra hEmpty
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨j,hjx⟩ := S.cover x
  let a := S.charts j
  let V := a '' (interior {u | D.score i u = 0} ∩ a.source)
  have hV : IsOpen V := a.isOpen_image_of_subset_source
    (isOpen_interior.inter a.open_source) inter_subset_right
  have hxV : a x ∈ V := mem_image_of_mem _ ⟨hx,hjx⟩
  have hNear : D.score i ∘ S.inverse j =ᶠ[𝓝 (a x)] (fun _ : Plane ↦ (0 : ℝ)) := by
    apply (hV.eventually_mem hxV).mono
    rintro v ⟨q,hq,rfl⟩
    change D.score i (S.inverse j (a q)) = 0
    rw [S.inverse_eq j (a.map_source hq.2), a.left_inv hq.2]
    exact (interior_subset (s := {u : M | D.score i u = 0})) hq.1
  have hZ := (interior_subset (s := {u : M | D.score i u = 0})) hx
  exact (D.regular j x hjx i hZ) (hNear.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))

/-- The closure of the cut region is unchanged by all regular original
score walls. -/
public theorem closure_open_materialFaceRegion_eq_closure_ball :
    closure (S.position ⁻¹' Metric.ball y r \ D.graph) =
      closure (S.position ⁻¹' Metric.ball y r) := by
  let K := S.position ⁻¹' Metric.ball y r
  have hOpen : IsOpen K := Metric.isOpen_ball.preimage S.proper.continuous
  have hDense : Dense D.graphᶜ :=
    interior_eq_empty_iff_dense_compl.mp ((D.isClosed_graph.isNowhereDense_iff).mp D.isNowhereDense_graph)
  exact (closure_mono sdiff_subset).antisymm
    (closure_minimal (by simpa only [sdiff_eq] using hDense.open_subset_closure_inter hOpen) isClosed_closure)

/-- If the sphere is absent, the actual final-face closures still
recover the full compact cut, even when the cut has no boundary
periods. The cover includes all final faces created by interior cuts. -/
public theorem iUnion_closure_finalFace_eq_closedBallCut_of_no_sphere [FiniteDimensional ℝ E]
    (hr : 0 ≤ r) (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    (hS : S.position ⁻¹' Metric.sphere y r = ∅) :
    (⋃ f, closure (F.finalFace f)) = S.position ⁻¹' Metric.closedBall y r := by
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hK : IsClosed (S.position ⁻¹' Metric.closedBall y r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  rw [← closure_iUnion_of_finite,F.iUnion_finalFace,F.closure_finalRegion hU,
    D.closure_open_materialFaceRegion_eq_closure_ball,
    S.preimage_ball_eq_preimage_closedBall_of_no_sphere y r hS,hK.closure_eq]

/-- If a whole material component lies inside the ball, the closures of
the final faces with their original representatives in that component
cover the component exactly. In particular no compact closed component
is removed merely because it contributes no sphere period. -/
public theorem iUnion_closure_finalFace_eq_retained_connectedComponent [FiniteDimensional ℝ E]
    (hr : 0 ≤ r) (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
    {x : M} (hx : connectedComponent x ⊆ S.position ⁻¹' Metric.ball y r) :
    (⋃ f : {f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) //
      (F.representative f).val ∈ connectedComponent x}, closure (F.finalFace f.val)) =
        connectedComponent x := by
  let U := S.position ⁻¹' Metric.ball y r \ D.graph
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  refine subset_antisymm (iUnion_subset fun f ↦ ?_) ?_
  · apply closure_minimal _ isClosed_connectedComponent
    have hC : connectedComponent (F.representative f.val).val = connectedComponent x :=
      (connectedComponent_eq f.property).symm
    exact sdiff_subset.trans ((connectedComponentIn_mono _ (subset_univ U)).trans
      ((connectedComponentIn_univ _).subset.trans hC.subset))
  · intro v hv
    have hvU : v ∈ closure U := D.closure_open_materialFaceRegion_eq_closure_ball.symm ▸
      subset_closure (hx hv)
    have hvF : v ∈ ⋃ f, closure (F.finalFace f) := by
      rw [← closure_iUnion_of_finite,F.iUnion_finalFace,F.closure_finalRegion hU]
      exact hvU
    obtain ⟨f,hf⟩ := mem_iUnion.mp hvF
    obtain ⟨q,hq,hqF⟩ := mem_closure_iff.mp hf _ isOpen_connectedComponent hv
    have hqC : q ∈ connectedComponent (F.representative f).val :=
      (connectedComponentIn_univ _).subset ((connectedComponentIn_mono _ (subset_univ U)) hqF.1)
    have he := (connectedComponent_eq hqC).trans (connectedComponent_eq hq).symm
    exact mem_iUnion.mpr ⟨⟨f,he ▸ (mem_connectedComponent (x := (F.representative f).val))⟩,hf⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
