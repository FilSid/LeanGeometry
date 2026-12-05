module

public import LeanGeometry.Ilmanen1995.RegularBallPrefixCutOpen
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges
import Mathlib.Topology.ContinuousMap.Basic

/-! # The actual prefix boundary from the retained physical closed graph -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A B G : Set M}

/-- All finer boundary visits over the retained graph are included in
the quotient. Their physical projection is preserved. -/
public structure RetainedBoundaryPresentation (A B G : Set M) where
  map : {w : ↥(boundary B) // w.val.project.val ∈ G} → ↥(boundary A)
  isQuotientMap : IsQuotientMap map
  project_map : ∀ w, (map w).val.project.val = w.val.val.project.val
  eq_iff_of_eventuallyEq : ∀ w w', A =ᶠ[𝓝 w.val.val.project.val] B → (map w = map w' ↔ w = w')

/-- The quotient by actual agreement of the coarse lifted point recovers
the whole coarse boundary, with its actual side-germ topology. -/
public noncomputable def RetainedBoundaryPresentation.homeomorph
    (P : RetainedBoundaryPresentation A B G) : Quotient (Setoid.ker P.map) ≃ₜ ↥(boundary A) :=
  Topology.IsQuotientMap.homeomorph (f := ⟨P.map,P.isQuotientMap.continuous⟩) P.isQuotientMap

@[simp] public theorem RetainedBoundaryPresentation.homeomorph_mk
    (P : RetainedBoundaryPresentation A B G) (w : {w : ↥(boundary B) // w.val.project.val ∈ G}) :
    P.homeomorph (Quotient.mk _ w) = P.map w := by
  rfl

/-- Express the same quotient directly on the retained visits in a true
occurrence presentation of the full face. Every occurrence over the
retained closed graph is included, including repeated vertex visits. -/
public theorem RetainedBoundaryPresentation.exists_quotientOfRetainedOccurrences
    {D : Type*} [TopologicalSpace D] [DiscreteTopology D] (next : Equiv.Perm D)
    (P : RetainedBoundaryPresentation A B G) (H : SlitBoundaryOccurrence next ≃ₜ ↥(boundary B)) :
    let X := {z : SlitBoundaryOccurrence next // (H z).val.project.val ∈ G}
    ∃ q : X → ↥(boundary A), IsQuotientMap q ∧
      (∀ z, (q z).val.project.val = (H z.val).val.project.val) ∧
      ∃ h : Quotient (Setoid.ker q) ≃ₜ ↥(boundary A), ∀ z, h (Quotient.mk _ z) = q z := by
  intro X
  let e : X ≃ₜ {w : ↥(boundary B) // w.val.project.val ∈ G} := H.subtype (fun _ ↦ Iff.rfl)
  let q : X → ↥(boundary A) := P.map ∘ e
  have hQ : IsQuotientMap q := P.isQuotientMap.comp e.isQuotientMap
  let qC : C(X,↥(boundary A)) := ⟨q,hQ.continuous⟩
  let h := Topology.IsQuotientMap.homeomorph (f := qC) hQ
  exact ⟨q,hQ,fun z ↦ P.project_map (e z),h,fun _ ↦ rfl⟩

/-- Restrict an actual comparison map to the physical graph of the
coarser boundary. It is a quotient map from a compact subspace of the
finer boundary. -/
public theorem exists_retainedBoundaryPresentation [T2Space M] [CompactSpace (MaterialCutOpen B)]
    (hG : IsClosed G) (hFront : frontier A = frontier B ∩ G)
    (q : MaterialCutOpen B → MaterialCutOpen A) (hQ : Continuous q)
    (hProj : ∀ w, (q w).project.val = w.project.val)
    (hOnto : ∀ z : ↥(boundary A), ∃ w : ↥(boundary B), q w.val = z.val)
    (hEq : ∀ w w', A =ᶠ[𝓝 w.project.val] B → (q w = q w' ↔ w = w')) :
    Nonempty (RetainedBoundaryPresentation A B G) := by
  let : T2Space (MaterialCutOpen A) := t2Space
  let : CompactSpace ↥(boundary B) := isCompact_iff_compactSpace.mp isCompact_boundary
  let X := {w : ↥(boundary B) // w.val.project.val ∈ G}
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (hG.preimage (continuous_subtype_val.comp continuous_projectBoundary)).isCompact
  let f (w : X) : ↥(boundary A) := ⟨q w.val.val,by
    change (q w.val.val).project.val ∈ frontier A
    rw [hProj,hFront]
    exact ⟨w.val.property,w.property⟩⟩
  have hf : Continuous f := (hQ.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hSurj : Surjective f := by
    intro z
    obtain ⟨w,hw⟩ := hOnto z
    have he : w.val.project.val = z.val.project.val :=
      (hProj w.val).symm.trans (congrArg (fun a : MaterialCutOpen A ↦ a.project.val) hw)
    have hz : z.val.project.val ∈ frontier A := z.property
    exact ⟨⟨w,he.symm ▸ ((hFront ▸ hz).2)⟩,Subtype.ext hw⟩
  refine ⟨⟨f,hf.isClosedMap.isQuotientMap hf hSurj,fun w ↦ hProj w.val.val,?_⟩⟩
  intro w w' h
  exact ⟨fun he ↦ Subtype.ext (Subtype.ext ((hEq w.val.val w'.val.val h).mp (congrArg Subtype.val he))),
    congrArg f⟩

end MaterialCutOpen

namespace RegularBallCoordinateArrangement

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1

variable {M E J : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- The actual boundary at any cutoff is recovered as a quotient of the
full lifted boundary restricted to the retained closed physical graph.
The common subdivision certifies the closedness of that graph. -/
public theorem exists_prefixBoundary_quotientOfRetainedFinal [Finite J] (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (F : MaterialFaceSlitFamily U) (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ g, F.chart g = materialComplexChart (S.charts (j g)))
    (hMin : ∀ g, PlanarCrosscutChainMinimizing
      (F.chart g '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
        (F.representative g).val) (F.cuts g))
    (f : ConnectedComponents ↥U) (depth : ConnectedComponents ↥U → ℕ) (α : J → ℝ → M)
    {marks : Set M} {n : J ⊕ F.Cut → ℕ} {p : ∀ k, Fin (n k+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)
    (hf : depth f ≤ (F.cuts f).length) (hOld : (⋃ i, α i '' I) = D.graph) :
    Nonempty (MaterialCutOpen.RetainedBoundaryPresentation (F.prefixFace f (depth f)) (F.finalFace f)
      ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth)) := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  let : CompactSpace (MaterialCutOpen (F.finalFace f)) := by
    rw [← F.prefixFace_length f]
    exact D.compactSpace_prefixCutOpen F j hCharts hMin hr hC2 f _
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hOutside (i : J) : Disjoint (α i '' I) U := disjoint_left.mpr fun x hx hxU ↦
    hxU.2 (hOld ▸ mem_iUnion.mpr ⟨i,hx⟩)
  have hOriginal : frontier (connectedComponentIn U (F.representative f).val) ⊆ ⋃ i, α i '' I := by
    rw [hOld]
    intro x hx
    have hClosure := frontier_subset_closure hx
    have hNot : x ∉ U := fun h ↦ (hC.frontier_eq ▸ hx).2
      (closure_connectedComponentIn_inter_subset ⟨hClosure,h⟩)
    exact D.frontier_open_faces_subset_graph hr
      (hU.frontier_eq.symm ▸ ⟨closure_mono (connectedComponentIn_subset _ _) hClosure,hNot⟩)
  have hFront := F.frontier_prefixFace_eq_final_inter_selectedCarrier f depth α hC hOutside hOriginal
  have hG : IsClosed ((⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth) := by
    rw [← F.prefix_closedGraph_eq depth α data]
    apply isClosed_iUnion_of_finite
    intro e
    let c := F.restrict_commonSubdivision_prefix depth α data
    rw [← c.carrier e, image_eq_range]
    exact (c.embed e).isClosed_range
  have hCompare := D.exists_compareCutOpen_prefixes F j hCharts hMin hr hC2 f hf
  dsimp only at hCompare
  rw [F.prefixFace_length f] at hCompare
  obtain ⟨q,hq,_,hp,hs,he⟩ := hCompare
  exact MaterialCutOpen.exists_retainedBoundaryPresentation hG hFront q hq hp hs he

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
