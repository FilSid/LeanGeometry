module

public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.RegularBallBoundaryChartTransport
public import LeanGeometry.Ilmanen1995.RegularBallMarkedOriginalLiftedHalfStrip
public import LeanGeometry.Ilmanen1995.RegularBallCrossingLiftedHalfStrip
public import LeanGeometry.Ilmanen1995.NativeInternalHalfPlaneCharts
public import LeanGeometry.Ilmanen1995.MaterialHalfPlaneBoxConversion

/-! # Inward embeddings of actual regular material faces -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable {U : Set M}

variable (hr : 0 ≤ r)
  (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
  (F : MaterialFaceSlitFamily U)
  (j : ConnectedComponents ↥U → ℕ)
  (hCharts : ∀ f : ConnectedComponents ↥U, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f : ConnectedComponents ↥U, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥U)

include hr hC2 j hCharts hMin

set_option maxHeartbeats 600000 in
/-- A relative chart at each actual boundary visit is obtained from the
physical frontier classification and the selected germ above that point. -/
public theorem exists_finalFace_boundaryHalfPlaneCharts
    (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph)
    (v : MaterialCutOpen (F.finalFace f)) (hv : v ∈ MaterialCutOpen.boundary (F.finalFace f)) :
    MaterialCutOpen.HasBoundaryHalfPlaneChart v := by
  subst U
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := D.finite_material_faces hr
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
    (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hLocal (x : ↥(closure (F.finalFace f))) :
      ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
  have hFront : v.project.val ∈ frontier (F.finalFace f) := hv
  rcases D.frontier_finalFace_cases hr F f hFront with ⟨hOriginal,hGraph⟩ | ⟨hInternal,_⟩
  · rcases D.active_scores_of_mem_face_frontier hr hOriginal with
      ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
    · by_cases hHit : v.project.val ∈ F.closedFaceSlits f
      · exact D.exists_cutOpen_final_markedOriginal_halfStrip hr hC2 F j hCharts hMin f v hGraph hHit
      · exact D.hasBoundaryHalfPlaneChart_final_of_unmarked hr F f (j f) (hCharts f)
          i (hC2 i (j f)) v hi hOnly hHit
    · let depth := (F.cuts f).length
      let vp : MaterialCutOpen (F.prefixFace f depth) := (F.prefixFace_length f).symm ▸ v
      have hTransport := F.fullPrefixBoundaryVisit_transport f v
      have hp : vp.project.val = v.project.val := hTransport.1
      have hi' : D.score i vp.project.val = 0 := hp.symm ▸ hi
      have hk' : D.score k vp.project.val = 0 := hp.symm ▸ hk
      obtain ⟨e,h0,he,hSide,_,_,_⟩ :=
        D.exists_cutOpen_prefix_crossing_halfStrip hr F j hCharts hMin hC2 f depth vp hik hi' hk'
      apply hTransport.2.2.mp
      exact ⟨e,h0,he,hSide⟩
  · exact F.exists_halfPlane_cutOpen_chart_of_internal_boundary f hU hLocal v hv hInternal

set_option maxHeartbeats 600000 in
/-- The actual compact cut-open face is pushed into its own open material
face at every positive time. Each separate cut side remains a separate
point, and omitted interior points are joined to the original rim. -/
public theorem exists_finalFace_inwardPush
    (hUEq : U = S.position ⁻¹' Metric.ball y r \ D.graph) :
    let X := MaterialCutOpen (F.finalFace f)
    let V : Set X := {x : MaterialCutOpen (F.finalFace f) | x.project.val ∈ F.finalFace f}
    ∃ push : X × I → X, Continuous push ∧
      (∀ a : I, IsClosedEmbedding (fun z ↦ push (z,a))) ∧
      (∀ z, push (z,0) = z) ∧
      (∀ a, MapsTo (fun z ↦ push (z,a)) V V) ∧
      (∀ a, 0 < a → range (fun z ↦ push (z,a)) ⊆ V) ∧
      (∀ a, ∃ step : InwardExteriorStep V, step.push = fun z ↦ push (z,a)) := by
  subst U
  intro X V
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : T2Space (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.t2Space
  have hLocal (x : ↥(closure (F.finalFace f))) :
      ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
  let : CompactSpace (MaterialCutOpen (F.finalFace f)) :=
    MaterialCutOpen.compactSpace (D.isCompact_closure_finalFace F f) hLocal
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
    (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hA : IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  exact F.exists_inwardPush_of_boundaryHalfPlaneCharts f hA
    (D.exists_finalFace_boundaryHalfPlaneCharts hr hC2 F j hCharts hMin f rfl)

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
