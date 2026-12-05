module

public import LeanGeometry.Ilmanen1995.PhysicalMaterialCollar
public import LeanGeometry.Ilmanen1995.RegularBallFinalFaceInward
import LeanGeometry.Ilmanen1995.CutOpenNativeInwardFrontier
import LeanGeometry.Ilmanen1995.NativeInternalPhysicalBoundaryGraph
import LeanGeometry.Ilmanen1995.RegularBallCrossingBoundaryGraph
import LeanGeometry.Ilmanen1995.RegularBallOriginalGraphCharts
import all LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis

/-! # A physical collar of the entire actual cut boundary -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Set Function Filter Topology
open scoped ContDiff unitInterval NNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

variable (hr : 0 ≤ r)
  (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
  (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph), PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))
include hr hC2 j hCharts hMin

set_option maxHeartbeats 600000 in
/-- All boundary visits of an actual final cut face admit a graph in
the common original material chart. Each producer selects the actual
bank of the visit before forgetting local geometric data. -/
public theorem exists_finalFace_physicalBoundaryGraph
    (v : MaterialCutOpen (F.finalFace f)) (hv : v ∈ MaterialCutOpen.boundary (F.finalFace f)) :
    Nonempty (PhysicalBoundaryGraph
      (fun q : MaterialCutOpen (F.finalFace f) ↦ F.chart f q.project.val)
      {q : MaterialCutOpen (F.finalFace f) | q.project.val ∈ F.finalFace f} v) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := D.finite_material_faces hr
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hLocal (x : ↥(closure (F.finalFace f))) :
      ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
  have hFront : v.project.val ∈ frontier (F.finalFace f) := hv
  rcases D.frontier_finalFace_cases hr F f hFront with ⟨hOriginal,hGraph⟩ | ⟨hInternal,_⟩
  · rcases D.active_scores_of_mem_face_frontier hr hOriginal with
      ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
    · by_cases hHit : v.project.val ∈ F.closedFaceSlits f
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hHit
        obtain ⟨z,w,hDir,hProj⟩ := D.slit_hit_parameters F f k hk hGraph
        exact D.exists_final_originalAttachment_physicalBoundaryGraph hr hC2 F j hCharts hMin
          f v k hDir hGraph hProj
      · exact D.exists_final_unmarked_original_physicalBoundaryGraph hr hC2 F j hCharts hMin
          f v i hi hOnly hHit
    · exact D.exists_final_crossing_physicalBoundaryGraph hr hC2 F j hCharts hMin f v hik hi hk
  · exact F.exists_physicalBoundaryGraph_of_internal_boundary f hU hLocal v hv hInternal

set_option maxHeartbeats 600000 in
/-- The genuine common subdivision and minimum slit chain of a regular
ball face have a uniform material collar. The field on abstract visits
has a local Lipschitz readout in the physical chart. Every positive-depth
circle embeds in the material plane, while the zero section keeps all
the visits even if their material projections repeat. -/
public theorem exists_finalFace_physical_collar :
    let X := MaterialCutOpen (F.finalFace f)
    let V : Set X := {x | x.project.val ∈ F.finalFace f}
    let p (x : X) := F.chart f x.project.val
    ∃ d : ↥Vᶜ → ℂ, Continuous d ∧
      (∀ b, ∃ (K : ℝ≥0) (g : ℂ → ℂ), LipschitzWith K g ∧
        d =ᶠ[𝓝 b] g ∘ (p ∘ Subtype.val)) ∧
      ∃ a : I, 0 < a ∧ a < 1 ∧
        ∃ c : ↥Vᶜ × I → X,
          IsClosedEmbedding c ∧ IsOpen (c '' (univ ×ˢ Iio (1 : I))) ∧
          (∀ b, c (b,0) = b.val) ∧
          (∀ b t, p (c (b,t)) = p b.val + (inwardDepth a t).val • d b) ∧
          (∀ b t, 0 < t → c (b,t) ∈ V) ∧
          ∀ t : I, 0 < t → IsClosedEmbedding (fun b : ↥Vᶜ ↦ p (c (b,t))) := by
  intro X V p
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : Finite (ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph)) := D.finite_material_faces hr
  let : T2Space (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.t2Space
  have hLocal (x : ↥(closure (F.finalFace f))) :
      ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
  let : CompactSpace (MaterialCutOpen (F.finalFace f)) := MaterialCutOpen.compactSpace (D.isCompact_closure_finalFace F f) hLocal
  have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hA : IsOpen (F.finalFace f) := by
    rw [← F.prefixFace_length f]
    exact F.isOpen_prefixFace f hU _
  have hV : IsOpen V := hA.preimage
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
  have hSource : closure (F.finalFace f) ⊆ (F.chart f).source :=
    (closure_mono (sdiff_subset : F.finalFace f ⊆ connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val)).trans
      (F.closure_source f)
  have hp : Continuous p := (F.chart f).continuousOn.comp_continuous
    (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
    (fun x ↦ hSource x.project.property)
  have hOpen := F.isOpenEmbedding_planarProject_interior f hA
  have hpI : InjOn p V := fun x hx y hy he ↦
    congrArg Subtype.val (hOpen.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  have hBoundary : MaterialCutOpen.boundary (F.finalFace f) = Vᶜ := by
    rw [MaterialCutOpen.boundary_eq_compl_range_ofInterior hA,MaterialCutOpen.range_ofInterior hA]
  have hNative (v : X) (hv : v ∉ V) : Nonempty (PhysicalBoundaryGraph p V v) :=
    D.exists_finalFace_physicalBoundaryGraph hr hC2 F j hCharts hMin f v (hBoundary.symm ▸ hv)
  let : CompactSpace ↥Vᶜ := isCompact_iff_compactSpace.mp hV.isClosed_compl.isCompact
  obtain ⟨d,hd,hRead,a,ha,ha₁,c,hC,hOpen,hZero,hMove,hPos⟩ :=
    exists_physical_material_collar hp hV hpI hNative
  refine ⟨d,hd,hRead,a,ha,ha₁,c,hC,hOpen,hZero,hMove,hPos,?_⟩
  intro t ht
  have hCont : Continuous (fun b : ↥Vᶜ ↦ p (c (b,t))) :=
    hp.comp (hC.continuous.comp (continuous_id.prodMk continuous_const))
  apply hCont.isClosedEmbedding
  intro b₁ b₂ hEq
  exact congrArg Prod.fst (hC.injective (hpI (hPos b₁ t ht) (hPos b₂ t ht) hEq))

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
