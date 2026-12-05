module

public import LeanGeometry.Ilmanen1995.ClosedBoundaryPushBoxes
public import LeanGeometry.Ilmanen1995.CutOpenFiniteInwardPush
public import LeanGeometry.Ilmanen1995.MaterialFinalFaces
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.MaterialClosedEdgeLift
public import LeanGeometry.Ilmanen1995.SlitBoundaryHalfEdges

/-! # Inward push boxes on the actual cut-open material face -/

namespace LeanGeometry.Ilmanen1995

open Set Function Topology
open scoped unitInterval

local notation "Half" => ℝ × {t : ℝ // 0 ≤ t}

namespace MaterialCutOpen

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- A centered half-plane chart for one actual lifted boundary visit. Its
zero-height axis consists exactly of the actual material boundary visits
in the chart. Distinct visits over the same physical point are separate. -/
@[expose] public def HasBoundaryHalfPlaneChart (x : MaterialCutOpen A) : Prop :=
  ∃ e : OpenPartialHomeomorph Half (MaterialCutOpen A),
    boundaryHalfPlaneOrigin ∈ e.source ∧ e boundaryHalfPlaneOrigin = x ∧
    ∀ z ∈ e.source, e z ∈ boundary A ↔ z.2.val = 0

/-- Normalizing the half-plane charts of the actual cut-open face gives
the closed boxes for a finite inward push, with the precise interior
readout from the native material projection. -/
public theorem exists_closedPushBoxes_of_halfPlaneCharts [LocallyConnectedSpace M]
    (hA : IsOpen A) (hCharts : ∀ x ∈ boundary A, HasBoundaryHalfPlaneChart x) :
    let V := {x : MaterialCutOpen A | x.project.val ∈ A}
    ∀ x ∉ V, ∃ c : I × I → MaterialCutOpen A, Continuous c ∧ Injective c ∧
      IsOpen (c '' inwardBoxCore) ∧ x ∈ c '' inwardBoxCore ∧
      ∀ z, c z ∈ V ↔ 0 < z.2 := by
  intro V x hx
  have hBoundary : boundary A = Vᶜ := by
    rw [boundary_eq_compl_range_ofInterior hA, range_ofInterior hA]
  have hxB : x ∈ boundary A := hBoundary.symm ▸ hx
  obtain ⟨e,hOrigin,hx',hSide⟩ := hCharts x hxB
  obtain ⟨c,hCont,hInj,hOpen,hAt,hCenter⟩ := exists_boundaryPushBox_of_halfPlaneChart e hOrigin hSide
  refine ⟨c,hCont,hInj,hOpen,hx' ▸ hCenter,fun z ↦ ?_⟩
  have hBz := hAt z
  rw [hBoundary] at hBz
  change c z ∉ V ↔ z.2 = 0 at hBz
  change c z ∈ V ↔ (0 : ℝ) < z.2.val
  constructor
  · intro hz
    have hne : z.2 ≠ 0 := fun h0 ↦ (hBz.mpr h0) hz
    exact lt_of_le_of_ne z.2.property.1 (fun h ↦ hne (Subtype.ext h.symm))
  · intro hz
    by_contra hn
    have hzero := hBz.mp hn
    exact (ne_of_gt hz) (congrArg Subtype.val hzero)

section Occurrences

variable {D : Type*} [TopologicalSpace D]

/-- It suffices to construct charts at the actual outgoing corner
visits and open interval visits of a boundary occurrence presentation.
Every incoming interval endpoint is its specified outgoing corner. -/
public theorem hasBoundaryHalfPlaneChart_of_occurrenceCharts
    (next : Equiv.Perm D)
    (H : SlitBoundaryOccurrence next ≃ₜ ↥(boundary A))
    (hCorner : ∀ d, HasBoundaryHalfPlaneChart (H (slitBoundaryCorner next d)).val)
    (hOpen : ∀ (d : D) (t : ↥(Ioo (0 : ℝ) 1)),
      HasBoundaryHalfPlaneChart (H (slitBoundaryPoint next d (openUnitParam t))).val) :
    ∀ x ∈ boundary A, HasBoundaryHalfPlaneChart x := by
  intro x hx
  obtain ⟨z, hz⟩ := H.surjective ⟨x,hx⟩
  obtain ⟨⟨d,t⟩,rfl⟩ := Quotient.exists_rep z
  have hRead : (H (slitBoundaryPoint next d t)).val = x := congrArg Subtype.val hz
  by_cases ht₀ : t = 0
  · subst t
    exact hRead ▸ hCorner d
  by_cases ht₁ : t = 1
  · subst t
    rw [slitBoundaryPoint_end] at hRead
    exact hRead ▸ hCorner (next d)
  let u : ↥(Ioo (0 : ℝ) 1) := ⟨t.val,
    lt_of_le_of_ne t.property.1 (fun h ↦ ht₀ (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h ↦ ht₁ (Subtype.ext h))⟩
  exact hRead ▸ hOpen d u

end Occurrences

end MaterialCutOpen

namespace MaterialFaceSlitFamily

variable {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U)

local notation "A" => F.finalFace f

/-- Half-plane charts at every actual lifted boundary visit give a
continuous family of embeddings of the compact cut-open face into
itself, moving the entire face into its actual interior at every
positive depth. -/
public theorem exists_inwardPush_of_boundaryHalfPlaneCharts (hA : IsOpen A)
    [CompactSpace (MaterialCutOpen A)]
    (hCharts : ∀ x ∈ MaterialCutOpen.boundary A, MaterialCutOpen.HasBoundaryHalfPlaneChart x) :
    let V := {x : MaterialCutOpen A | x.project.val ∈ A}
    ∃ P : MaterialCutOpen A × I → MaterialCutOpen A, Continuous P ∧
      (∀ a, IsClosedEmbedding (fun z ↦ P (z,a))) ∧
      (∀ z, P (z,0) = z) ∧
      (∀ a, MapsTo (fun z ↦ P (z,a)) V V) ∧
      (∀ a, 0 < a → range (fun z ↦ P (z,a)) ⊆ V) ∧
      (∀ a, ∃ step : InwardExteriorStep V, step.push = fun z ↦ P (z,a)) := by
  intro V
  let _ : T2Space (MaterialCutOpen A) := MaterialCutOpen.t2Space
  have hV : IsOpen V := hA.preimage (continuous_subtype_val.comp MaterialCutOpen.continuous_project)
  exact exists_global_inward_push_of_closed_boxes hV
    (MaterialCutOpen.exists_closedPushBoxes_of_halfPlaneCharts hA hCharts)

end MaterialFaceSlitFamily

end LeanGeometry.Ilmanen1995
