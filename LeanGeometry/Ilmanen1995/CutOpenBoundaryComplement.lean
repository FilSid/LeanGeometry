module

public import LeanGeometry.Ilmanen1995.RegularBallCutOpenFace
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
public import LeanGeometry.Ilmanen1995.PlanarComplementComponents

/-! # Planar complementary components of cut-open boundary cycles -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology

local notation "I" => unitInterval

/-- If an open region has compact closure inside a chart, its chart
frontier in the whole target is exactly the image of its material frontier. -/
public theorem chart_image_frontier_of_compact_closure
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph M Y) {A : Set M} (hA : IsOpen A)
    (hS : closure A ⊆ e.source) (hK : IsCompact (closure A)) :
    e '' frontier A = frontier (e '' A) := by
  have hAS : A ⊆ e.source := subset_closure.trans hS
  have hCl : e '' closure A = closure (e '' A) := by
    refine subset_antisymm ?_ (closure_minimal (image_mono subset_closure)
      (hK.image_of_continuousOn (e.continuousOn.mono hS)).isClosed)
    rintro _ ⟨x,hx,rfl⟩
    exact mem_closure_image (e.continuousOn.continuousAt (e.open_source.mem_nhds (hS hx))) hx
  rw [hA.frontier_eq,(e.isOpen_image_of_subset_source hA hAS).frontier_eq,← hCl]
  ext y
  constructor
  · rintro ⟨x,⟨hx,hxA⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro ⟨w,hw,he⟩
    exact hxA (e.injOn (hAS hw) (hS hx) he ▸ hw)
  · rintro ⟨⟨x,hx,rfl⟩,hxA⟩
    exact ⟨x,⟨hx,fun h ↦ hxA (mem_image_of_mem _ h)⟩,rfl⟩

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A : Set M}
  (e : OpenPartialHomeomorph M ℂ) (hA : IsOpen A)
  (hS : closure A ⊆ e.source) (hK : IsCompact (closure A))

/-- The literal material projection of a cut-open boundary point,
in a chart containing the face closure, belongs to the planar complement. -/
@[expose] public noncomputable def chartBoundaryComplementPoint (z : ↥(boundary A)) : ↥(e '' A)ᶜ :=
  ⟨e z.val.project.val,fun h ↦
    ((e.isOpen_image_of_subset_source hA (subset_closure.trans hS)).frontier_eq ▸
      ((chart_image_frontier_of_compact_closure e hA hS hK) ▸
        mem_image_of_mem e z.property)).2 h⟩

/-- The chart projection of the genuine cut-open boundary is continuous
with values in the closed planar complement. -/
public theorem continuous_chartBoundaryComplementPoint :
    Continuous (chartBoundaryComplementPoint e hA hS hK) := by
  apply Continuous.subtype_mk
  apply continuousOn_univ.mp
  exact e.continuousOn.comp (continuous_subtype_val.comp continuous_projectBoundary).continuousOn
    (fun z _ ↦ hS (frontier_subset_closure z.property))

end MaterialCutOpen

section BoundaryCycles

variable {M D : Type*} [TopologicalSpace M] [TopologicalSpace D] [DiscreteTopology D]
  {A : Set M} (e : OpenPartialHomeomorph M ℂ) (hA : IsOpen A)
  (hS : closure A ⊆ e.source) (hK : IsCompact (closure A))
  (next : Equiv.Perm D) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary A))

local notation "q" => MaterialCutOpen.chartBoundaryComplementPoint e hA hS hK ∘ H
local notation "Q" => (e '' A)ᶜ

include H in
private theorem chart_proj_mem_component_of_same_cycle {u v : SlitBoundaryOccurrence next}
    (h : slitBoundaryCycle next u = slitBoundaryCycle next v) :
    (q u).val ∈ connectedComponentIn Q (q v).val := by
  have hh : u ∈ connectedComponent v :=
    (slitBoundary_connectedComponent_eq_cycle_fiber next v).symm ▸ h
  have hC : Continuous q := (MaterialCutOpen.continuous_chartBoundaryComplementPoint e hA hS hK).comp
    H.continuous
  have hh' : q u ∈ connectedComponent (q v) :=
    (isConnected_connectedComponent.image q hC.continuousOn).subset_connectedComponent
      (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hh)
  rw [connectedComponentIn_eq_image (q v).property]
  exact mem_image_of_mem _ hh'

/-- Every actual cut-open boundary cycle has one well-defined complementary
component. The assignment uses the literal chart projection of its
occurrence points and preserves each cycle label before projecting. -/
@[expose] public noncomputable def slitBoundaryCycleComplementComponent :
    EdgeSideOrbit next → ConnectedComponents ↥Q :=
  Quotient.lift (fun d ↦ ConnectedComponents.mk (q (slitBoundaryCorner next d))) (by
    intro d k hdk
    have h : slitBoundaryCycle next (slitBoundaryCorner next d) =
        slitBoundaryCycle next (slitBoundaryCorner next k) := Quotient.sound hdk
    have hx := chart_proj_mem_component_of_same_cycle e hA hS hK next H h
    rw [connectedComponentIn_eq_image (q (slitBoundaryCorner next k)).property] at hx
    obtain ⟨z,hz,he⟩ := hx
    exact ConnectedComponents.coe_eq_coe'.mpr (Subtype.ext he ▸ hz))

/-- The cycle's complement label can be read at any occurrence point,
including a repeated endpoint with its own cut-open visit. -/
public theorem slitBoundaryCycleComplementComponent_apply (z : SlitBoundaryOccurrence next) :
    slitBoundaryCycleComplementComponent e hA hS hK next H (slitBoundaryCycle next z) =
      ConnectedComponents.mk (q z) := by
  obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
  let c := slitBoundaryCorner next d
  let p := slitBoundaryPoint next d t
  change ConnectedComponents.mk (q c) = ConnectedComponents.mk (q p)
  have h : slitBoundaryCycle next c = slitBoundaryCycle next p := by
    simp [c,p,slitBoundaryCorner]
  have hx := chart_proj_mem_component_of_same_cycle e hA hS hK next H h
  rw [connectedComponentIn_eq_image (q p).property] at hx
  obtain ⟨w,hw,he⟩ := hx
  exact ConnectedComponents.coe_eq_coe'.mpr (Subtype.ext he ▸ hw)

/-- The whole planar trace of an actual occurrence cycle lies in the
frontier of its assigned closed complementary component. -/
public theorem slitBoundaryCycle_image_subset_frontier_complementComponent
    (z : SlitBoundaryOccurrence next) :
    (fun u ↦ e (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} ⊆
      frontier (connectedComponentIn Q (q z).val) := by
  rintro _ ⟨u,hu,rfl⟩
  have hIn : e (H u).val.project.val ∈ connectedComponentIn Q (q z).val :=
    chart_proj_mem_component_of_same_cycle e hA hS hK next H hu
  have hFront : e (H u).val.project.val ∈ frontier (e '' A) :=
    (chart_image_frontier_of_compact_closure e hA hS hK) ▸ mem_image_of_mem e (H u).property
  refine ⟨subset_closure hIn,fun h ↦ ?_⟩
  have hNot := interior_mono (connectedComponentIn_subset Q (q z).val) h
  rw [interior_compl] at hNot
  exact hNot (frontier_subset_closure hFront)

/-- If the cut-open boundary covers the material frontier, every
complementary component is the label of at least one actual cycle. -/
public theorem slitBoundaryCycleComplementComponent_surjective
    (hNonempty : A.Nonempty)
    (hProj : Surjective (MaterialCutOpen.projectBoundary : ↥(MaterialCutOpen.boundary A) → ↥(frontier A))) :
    Surjective (slitBoundaryCycleComplementComponent e hA hS hK next H) := by
  have hP : IsOpen (e '' A) := e.isOpen_image_of_subset_source hA (subset_closure.trans hS)
  intro k
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe k
  obtain ⟨x,hx,hC⟩ := planar_complement_component_meets_frontier hP
    (hNonempty.image e) z.property
  obtain ⟨p,hp,he⟩ := (chart_image_frontier_of_compact_closure e hA hS hK).symm ▸ hx
  obtain ⟨v,hv⟩ := hProj ⟨p,hp⟩
  obtain ⟨u,rfl⟩ := H.surjective v
  refine ⟨slitBoundaryCycle next u,?_⟩
  rw [slitBoundaryCycleComplementComponent_apply]
  have hv' : (q u).val = x := (congrArg (fun t : ↥(frontier A) ↦ e t.val) hv).trans he
  have hC' : (q u).val ∈ connectedComponentIn Q z.val := hv'.symm ▸ hC
  rw [connectedComponentIn_eq_image z.property] at hC'
  obtain ⟨w,hw,heq⟩ := hC'
  exact ConnectedComponents.coe_eq_coe'.mpr (Subtype.ext heq ▸ hw)

end BoundaryCycles

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] {U : Set M} (F : MaterialFaceSlitFamily U)
  (f : ConnectedComponents ↥U)

/-- Applying the chosen chart sends removal of the first `k` material
slits to removal of exactly the first `k` planar segments. -/
public theorem chart_image_materialCutPrefix (k : ℕ) :
    let C := connectedComponentIn U (F.representative f).val
    (F.chart f) '' (C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k},
      F.path ⟨f,d.val⟩ '' I) =
      planarCrosscutDomain (F.chart f '' C) ((F.cuts f).take k) := by
  intro C
  let e := F.chart f
  let P := planarCrosscutDomain (e '' C) ((F.cuts f).take k)
  change e '' (C \ _) = P
  rw [← F.image_planarCutPrefix_eq_material_sdiff f k,image_image]
  have hT : P ⊆ e.target := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := (planarCrosscutDomain_subset_avoiding (e '' C) _).1 hz
    exact e.map_source (F.closure_source f (subset_closure hw))
  exact (show EqOn (e ∘ e.symm) id P from fun z hz ↦ e.right_inv (hT hz)).image_eq.trans
    (image_id P)

/-- At any cut prefix, the full planar frontier is the chart image of
the actual material frontier, provided the original face is open and
has compact closure. -/
public theorem chart_image_frontier_materialCutPrefix [T2Space M] [LocallyConnectedSpace M]
    (hU : IsOpen U) (hC : IsCompact (closure (connectedComponentIn U (F.representative f).val)))
    (k : ℕ) :
    let C := connectedComponentIn U (F.representative f).val
    let A := C \ ⋃ d : {d : Fin (F.cuts f).length // d.val < k}, F.path ⟨f,d.val⟩ '' I
    let P := planarCrosscutDomain (F.chart f '' C) ((F.cuts f).take k)
    IsOpen A ∧ IsCompact (closure A) ∧ closure A ⊆ (F.chart f).source ∧
      (F.chart f) '' frontier A = frontier P := by
  intro C A P
  have hA : IsOpen A := hU.connectedComponentIn.sdiff
    (isClosed_iUnion_of_finite fun d ↦ F.isClosed_closed_path ⟨f,d.val⟩)
  have hSub : closure A ⊆ closure C := closure_mono sdiff_subset
  have hK : IsCompact (closure A) := hC.of_isClosed_subset isClosed_closure hSub
  exact ⟨hA,hK,hSub.trans (F.closure_source f),(chart_image_frontier_of_compact_closure (F.chart f) hA
    (hSub.trans (F.closure_source f)) hK).trans (congrArg frontier (F.chart_image_materialCutPrefix f k))⟩

/-- The complete removal of the selected material slits is exactly
the full planar cut in its chosen chart. -/
public theorem chart_image_finalFace :
    (F.chart f) '' F.finalFace f =
      planarCrosscutDomain (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f) := by
  have h := F.chart_image_materialCutPrefix f (F.cuts f).length
  dsimp only at h
  rw [List.take_length] at h
  refine Eq.trans (congrArg (fun A : Set M ↦ (F.chart f) '' A) ?_) h
  unfold finalFace
  congr 1
  ext x
  simp only [mem_iUnion,Subtype.exists,exists_prop]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨i,i.isLt,hi⟩,fun ⟨i,_,hi⟩ ↦ ⟨i,hi⟩⟩

end MaterialFaceSlitFamily

namespace RegularBallCoordinateArrangement

open scoped ContDiff

local notation "Plane" => ℝ × ℝ

variable {M E Darts : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Darts] [DiscreteTopology Darts]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph) (F.representative f).val) (F.cuts f))
  (f : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph))

include j hCharts hMin in
/-- The occurrence boundary of the selected actual final face maps onto
the components of its closed planar complement. Each cycle's trace is
contained in the frontier of its assigned complement component. -/
public theorem exists_finalFace_cycle_complement_map (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (next : Equiv.Perm Darts) (H : SlitBoundaryOccurrence next ≃ₜ ↥(MaterialCutOpen.boundary (F.finalFace f))) :
    let P := planarCrosscutDomain
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f)
    ∃ π : EdgeSideOrbit next → ConnectedComponents ↥Pᶜ, Surjective π ∧
      ∀ z : SlitBoundaryOccurrence next, ∃ w : ↥Pᶜ,
        w.val = F.chart f (H z).val.project.val ∧
        π (slitBoundaryCycle next z) = ConnectedComponents.mk w ∧
        (fun u ↦ F.chart f (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} ⊆
          frontier (connectedComponentIn Pᶜ w.val) := by
  intro P
  let A := F.finalFace f
  let e := F.chart f
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hA : IsOpen A := hU.connectedComponentIn.sdiff
    (isClosed_iUnion_of_finite fun k ↦ F.isClosed_closed_path ⟨f,k⟩)
  have hS : closure A ⊆ e.source := (closure_mono sdiff_subset).trans (F.closure_source f)
  have hK : IsCompact (closure A) := D.isCompact_closure_finalFace F f
  have hSurj : Surjective (MaterialCutOpen.projectBoundary :
      ↥(MaterialCutOpen.boundary A) → ↥(frontier A)) := by
    apply MaterialCutOpen.surjective_projectBoundary (MaterialCutOpen.surjective_project ?_)
    intro x
    obtain ⟨ι,_,hB⟩ := D.exists_centered_finalFace_banks hr hC2 F j hCharts hMin f x.property
    exact ⟨ι,hB⟩
  let R (W : Set ℂ) : Prop :=
    ∃ π : EdgeSideOrbit next → ConnectedComponents ↥Wᶜ, Surjective π ∧
      ∀ z : SlitBoundaryOccurrence next, ∃ w : ↥Wᶜ,
        w.val = e (H z).val.project.val ∧
        π (slitBoundaryCycle next z) = ConnectedComponents.mk w ∧
        (fun u ↦ e (H u).val.project.val) '' {u | slitBoundaryCycle next u = slitBoundaryCycle next z} ⊆
          frontier (connectedComponentIn Wᶜ w.val)
  change R P
  have hImg : e '' A = P := F.chart_image_finalFace f
  rw [← hImg]
  refine ⟨slitBoundaryCycleComplementComponent e hA hS hK next H,
    slitBoundaryCycleComplementComponent_surjective e hA hS hK next H
      (F.isConnected_finalFace f).nonempty hSurj,?_⟩
  intro z
  exact ⟨MaterialCutOpen.chartBoundaryComplementPoint e hA hS hK (H z),rfl,
    slitBoundaryCycleComplementComponent_apply e hA hS hK next H z,
    slitBoundaryCycle_image_subset_frontier_complementComponent e hA hS hK next H z⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
