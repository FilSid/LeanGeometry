module

public import LeanGeometry.Ilmanen1995.RegularBallZeroPrefixBanks
public import LeanGeometry.Ilmanen1995.ClosedComplementFrontier

/-! # Exactly one zero-prefix boundary cycle per planar complement component -/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Set Function Topology

section Cycles

variable {M D : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D]
  {A : Set M} (e : OpenPartialHomeomorph M ℂ) (hA : IsOpen A)
  (hS : closure A ⊆ e.source) (hK : IsCompact (closure A))
  (next : Equiv.Perm D) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))

local notation "q" => MaterialCutOpen.chartBoundaryComplementPoint e hA hS hK ∘ H
local notation "P" => e '' A
local notation "π" => slitBoundaryCycleComplementComponent e hA hS hK next H

/-- If every frontier point has a unique cut-open visit, the occurrence
cycle over a closed complementary component traces its entire frontier.
The resulting label map is bijective. -/
theorem slitBoundaryCycleComplementComponent_bijective_of_projectBoundaryHomeomorph
    (hConn : IsConnected A)
    (J : ↥(MaterialCutOpen.boundary A) ≃ₜ ↥(frontier A))
    (hJ : ∀ z, J z = MaterialCutOpen.projectBoundary z) :
    Bijective π ∧ ∀ z : SlitBoundaryOccurrence next,
      (fun u ↦ e (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} =
        frontier (connectedComponentIn Pᶜ (q z).val) := by
  have hP : IsOpen P := e.isOpen_image_of_subset_source hA (subset_closure.trans hS)
  have hPC : IsConnected P := hConn.image _ (e.continuousOn.mono (subset_closure.trans hS))
  have hChart := chart_image_frontier_of_compact_closure e hA hS hK
  let g (z : SlitBoundaryOccurrence next) : ↥(frontier P) :=
    ⟨(q z).val,hChart ▸ mem_image_of_mem e (H z).property⟩
  have hG : Continuous g :=
    (continuous_subtype_val.comp ((MaterialCutOpen.continuous_chartBoundaryComplementPoint
      e hA hS hK).comp H.continuous)).subtype_mk _
  have hProject : Bijective (MaterialCutOpen.projectBoundary :
      ↥(MaterialCutOpen.boundary A) → ↥(frontier A)) := by
    have he : (⇑J : ↥(MaterialCutOpen.boundary A) → ↥(frontier A)) =
        MaterialCutOpen.projectBoundary := funext hJ
    exact he ▸ J.bijective
  have hGInj : Injective g := by
    intro u v he
    apply H.injective
    apply hProject.1
    apply Subtype.ext
    exact e.injOn (hS (frontier_subset_closure (H u).property))
      (hS (frontier_subset_closure (H v).property)) (congrArg Subtype.val he)
  have hGSurj : Surjective g := by
    intro x
    have hx : x.val ∈ e '' frontier A := by rw [hChart]; exact x.property
    obtain ⟨w,hw,he⟩ := hx
    obtain ⟨z,hz⟩ := hProject.2 ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := H.surjective z
    exact ⟨u,Subtype.ext ((congrArg (fun y : ↥(frontier A) ↦ e y.val) hz).trans he)⟩
  have hFrontCompact : IsCompact (frontier A) := hK.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  let _ : CompactSpace ↥(frontier A) := isCompact_iff_compactSpace.mp hFrontCompact
  let _ : CompactSpace ↥(MaterialCutOpen.boundary A) := J.symm.compactSpace
  let _ : CompactSpace (SlitBoundaryOccurrence next) := H.symm.compactSpace
  let G := (hG.isClosedEmbedding hGInj).isEmbedding.toHomeomorphOfSurjective hGSurj
  have hTrace (z : SlitBoundaryOccurrence next) :
      (fun u ↦ e (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} =
        frontier (connectedComponentIn Pᶜ (q z).val) := by
    refine Subset.antisymm
      (slitBoundaryCycle_image_subset_frontier_complementComponent e hA hS hK next H z) ?_
    let L := frontier (connectedComponentIn Pᶜ (q z).val)
    have hL : L ⊆ frontier P := by
      rw [show L = _ from frontier_planarComplementComponent_eq hP (q z).property]
      exact inter_subset_left
    let w (p : L) := G.symm ⟨p.val,hL p.property⟩
    have hw : Continuous w := G.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    let _ : ConnectedSpace L := isConnected_iff_connectedSpace.mp
      (isConnected_frontier_connectedComponentIn_planarComplement hP hPC (q z).property)
    have hzL : (g z).val ∈ L :=
      slitBoundaryCycle_image_subset_frontier_complementComponent e hA hS hK next H z
        ⟨z,rfl,rfl⟩
    have hzW : z ∈ range w := ⟨⟨(g z).val,hzL⟩,G.symm_apply_apply z⟩
    intro x hx
    let u := w ⟨x,hx⟩
    have hu : u ∈ connectedComponent z :=
      (isConnected_range hw).isPreconnected.subset_connectedComponent hzW (mem_range_self _)
    refine ⟨u, (slitBoundary_connectedComponent_eq_cycle_fiber next z ▸ hu), ?_⟩
    have he := G.apply_symm_apply ⟨x,hL hx⟩
    exact congrArg Subtype.val he
  refine ⟨⟨?_,slitBoundaryCycleComplementComponent_surjective e hA hS hK next H
    hConn.nonempty hProject.2⟩,hTrace⟩
  intro a b hab
  obtain ⟨d,rfl⟩ := Quotient.exists_rep a
  obtain ⟨k,rfl⟩ := Quotient.exists_rep b
  let u := slitBoundaryCorner next d
  let v := slitBoundaryCorner next k
  change slitBoundaryCycle next u = slitBoundaryCycle next v
  change π (slitBoundaryCycle next u) = π (slitBoundaryCycle next v) at hab
  rw [slitBoundaryCycleComplementComponent_apply,slitBoundaryCycleComplementComponent_apply] at hab
  have hvC : (q v).val ∈ connectedComponentIn Pᶜ (q u).val := by
    rw [connectedComponentIn_eq_image (q u).property]
    exact ⟨q v,ConnectedComponents.coe_eq_coe'.mp hab.symm,rfl⟩
  have hDiff := connectedComponentIn_eq hvC
  have hV : (g v).val ∈ frontier (connectedComponentIn Pᶜ (q v).val) :=
    slitBoundaryCycle_image_subset_frontier_complementComponent e hA hS hK next H v ⟨v,rfl,rfl⟩
  have hIn := hDiff.symm ▸ hV
  obtain ⟨w,hw,he⟩ := (hTrace u).symm ▸ hIn
  have heq : w = v := hGInj (Subtype.ext he)
  exact (heq ▸ hw).symm

end Cycles

namespace RegularBallCoordinateArrangement

variable {M E Darts : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Darts] [DiscreteTopology Darts]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- The real zero-prefix material face, in a chart containing its
closure, has exactly one actual boundary cycle for each complementary
component. The chart trace of a cycle equals the whole assigned frontier. -/
theorem exists_zeroPrefix_cycle_complement_bijection
    (hr : 0 ≤ r) {seed : M} (hseed : seed ∈ U)
    (e : OpenPartialHomeomorph M ℂ) (hS : closure (connectedComponentIn U seed) ⊆ e.source)
    (next : Equiv.Perm Darts)
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (connectedComponentIn U seed))) :
    let C := connectedComponentIn U seed
    let P := e '' C
    ∃ π : EdgeSideOrbit next → ConnectedComponents ↥Pᶜ, Bijective π ∧
      ∀ z : SlitBoundaryOccurrence next, ∃ w : ↥Pᶜ,
        w.val = e (H z).val.project.val ∧ π (slitBoundaryCycle next z) = ConnectedComponents.mk w ∧
        (fun u ↦ e (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} =
          frontier (connectedComponentIn Pᶜ w.val) := by
  intro C P
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen C := hU.connectedComponentIn
  have hConn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hseed
  have hKC : IsCompact (closure C) := by
    have hB := S.proper.isCompact_preimage (isCompact_closedBall y r)
    exact hB.of_isClosed_subset isClosed_closure
      (closure_minimal ((connectedComponentIn_subset U seed).trans
        (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall)))
        (Metric.isClosed_closedBall.preimage S.proper.continuous))
  obtain ⟨J,hJ⟩ := D.exists_zeroPrefix_boundary_projection_homeomorph hr hseed
  obtain ⟨hBij,hCycle⟩ := slitBoundaryCycleComplementComponent_bijective_of_projectBoundaryHomeomorph
    e hC hS hKC next H hConn J hJ
  refine ⟨slitBoundaryCycleComplementComponent e hC hS hKC next H,hBij,fun z ↦ ?_⟩
  exact ⟨MaterialCutOpen.chartBoundaryComplementPoint e hC hS hKC (H z),rfl,
    slitBoundaryCycleComplementComponent_apply e hC hS hKC next H z,hCycle z⟩

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
