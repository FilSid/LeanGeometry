module

public import LeanGeometry.Ilmanen1995.MaterialPrefixBoundaryOpenOccurrences

/-! # The canonical cut-forgetting map on every retained boundary visit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A B G : Set M}

/-- The compact boundary quotient keeps the exact supplied comparison map,
also where it identifies multiple finer visits at a vertex. -/
public theorem exists_retainedBoundaryPresentation_exact
    [T2Space M] [CompactSpace (MaterialCutOpen B)]
    (hG : IsClosed G) (hFront : frontier A = frontier B ∩ G)
    (q : MaterialCutOpen B → MaterialCutOpen A) (hQ : Continuous q)
    (hProj : ∀ w, (q w).project.val = w.project.val)
    (hOnto : ∀ z : ↥(boundary A), ∃ w : ↥(boundary B), q w.val = z.val)
    (hEq : ∀ w w', A =ᶠ[𝓝 w.project.val] B → (q w = q w' ↔ w = w')) :
    ∃ P : RetainedBoundaryPresentation A B G, ∀ w, (P.map w).val = q w.val.val := by
  let : T2Space (MaterialCutOpen A) := t2Space
  let : CompactSpace ↥(boundary B) := isCompact_iff_compactSpace.mp isCompact_boundary
  let X := {w : ↥(boundary B) // w.val.project.val ∈ G}
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (hG.preimage (continuous_subtype_val.comp continuous_projectBoundary)).isCompact
  let f (w : X) : ↥(boundary A) := ⟨q w.val.val,by
    change (q w.val.val).project.val ∈ frontier A
    rw [hProj,hFront]
    exact ⟨w.val.property,w.property⟩⟩
  have hf : Continuous f :=
    (hQ.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hSurj : Surjective f := by
    intro z
    obtain ⟨w,hw⟩ := hOnto z
    have he : w.val.project.val = z.val.project.val :=
      (hProj w.val).symm.trans (congrArg (fun a : MaterialCutOpen A ↦ a.project.val) hw)
    have hz : z.val.project.val ∈ frontier A := z.property
    exact ⟨⟨w,he.symm ▸ ((hFront ▸ hz).2)⟩,Subtype.ext hw⟩
  refine ⟨⟨f,hf.isClosedMap.isQuotientMap hf hSurj,fun w ↦ hProj w.val.val,?_⟩,fun _ ↦ rfl⟩
  intro w w' h
  exact ⟨fun he ↦ Subtype.ext (Subtype.ext ((hEq w.val.val w'.val.val h).mp (congrArg Subtype.val he))),
    congrArg f⟩

/-- When coarser centered banks exist over the finer closure, the
boundary comparison is the actual restriction of cut forgetting. -/
public theorem exists_retainedBoundaryPresentation_forgetCuts
    [T2Space M] [LocallyConnectedSpace M] [CompactSpace (MaterialCutOpen B)]
    (hG : IsClosed G) (hFront : frontier A = frontier B ∩ G)
    (hA : IsOpen A) (hB : IsOpen B) (hSub : B ⊆ A) (hDense : A ⊆ closure B)
    (hLocal : ∀ x : ↥(closure B), ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι)) :
    ∃ P : RetainedBoundaryPresentation A B G,
      ∀ w, (P.map w).val = forgetCuts hSub hLocal w.val.val :=
  exists_retainedBoundaryPresentation_exact hG hFront (forgetCuts hSub hLocal)
    (continuous_forgetCuts hSub hLocal) (forgetCuts_project_val hSub hLocal)
    (surjective_forgetCuts_boundary hA hB hSub hDense hLocal)
    (forgetCuts_eq_iff_of_eventuallyEq hSub hLocal)

end MaterialCutOpen

namespace RegularBallCoordinateArrangement

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- For every physical prefix of the actual regular-ball slit family,
the retained-final boundary quotient forgets cuts on the nose. Its
readout applies to every vertex visit as well as every open edge. -/
public theorem exists_prefixBoundary_canonicalRetainedFinal [Finite J] (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ g, F.chart g = materialComplexChart (S.charts (j g)))
    (hMin : ∀ g, PlanarCrosscutChainMinimizing
      (F.chart g '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative g).val) (F.cuts g))
    (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ) (α : J → ℝ → M)
    {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ k, Fin (n k+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)
    (hOld : (⋃ i, α i '' I) = D.graph) :
    ∃ (hLocal : ∀ x : ↥(closure (F.finalFace f)), ∃ ι : Type,
        Nonempty (MaterialCenteredBankFamily (F.prefixFace f (depth f)) x.val ι))
      (P : MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
        ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth)),
      ∀ w, (P.map w).val = MaterialCutOpen.forgetCuts
        (F.finalFace_subset_prefixFace f (depth f)) hLocal w.val.val := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : CompactSpace (MaterialCutOpen (F.finalFace f)) := by
    rw [← F.prefixFace_length f]
    exact D.compactSpace_prefixCutOpen F j hCharts hMin hr hC2 f _
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hA := F.isOpen_prefixFace f hU (depth f)
  have hB : IsOpen (F.finalFace f) := F.prefixFace_length f ▸ F.isOpen_prefixFace f hU _
  have hClosure : closure (F.prefixFace f (depth f)) = closure (F.finalFace f) :=
    (F.closure_prefixFace f (depth f) hC).trans (F.closure_finalFace f hC).symm
  have hLocal (x : ↥(closure (F.finalFace f))) :
      ∃ ι : Type, Nonempty (MaterialCenteredBankFamily (F.prefixFace f (depth f)) x.val ι) := by
    have hx : x.val ∈ closure (F.prefixFace f (depth f)) := hClosure.symm ▸ x.property
    obtain ⟨ι,_,h⟩ := D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f (depth f) hx
    exact ⟨ι,h⟩
  have hOutside (i : J) : Disjoint (α i '' I) U := disjoint_left.mpr fun x hx hxU ↦
    hxU.2 (hOld ▸ mem_iUnion.mpr ⟨i,hx⟩)
  have hOriginal : frontier (connectedComponentIn U (F.representative f).val) ⊆ ⋃ i, α i '' I := by
    rw [hOld]
    intro x hx
    have hCl := frontier_subset_closure hx
    have hNot : x ∉ U := fun h ↦ (hC.frontier_eq ▸ hx).2
      (closure_connectedComponentIn_inter_subset ⟨hCl,h⟩)
    exact D.frontier_open_faces_subset_graph hr
      (hU.frontier_eq.symm ▸ ⟨closure_mono (connectedComponentIn_subset _ _) hCl,hNot⟩)
  have hFront := F.frontier_prefixFace_eq_final_inter_selectedCarrier f depth α hC hOutside hOriginal
  have hG : IsClosed ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth) := by
    rw [← F.prefix_closedGraph_eq depth α data]
    apply isClosed_iUnion_of_finite
    intro e
    let c := F.restrict_commonSubdivision_prefix depth α data
    rw [← c.carrier e,image_eq_range]
    exact (c.embed e).isClosed_range
  have hDense : F.prefixFace f (depth f) ⊆ closure (F.finalFace f) :=
    subset_closure.trans hClosure.le
  exact ⟨hLocal,MaterialCutOpen.exists_retainedBoundaryPresentation_forgetCuts
    hG hFront hA hB (F.finalFace_subset_prefixFace f (depth f)) hDense hLocal⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
