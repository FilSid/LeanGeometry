module

public import LeanGeometry.Ilmanen1995.NestedMaterialCuts
public import LeanGeometry.Ilmanen1995.GluedComponents
import all LeanGeometry.Ilmanen1995.GluedComponents
import all LeanGeometry.Ilmanen1995.RegularBallBoundaryComponents

/-! # Connected components as subsets of the material surface -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology

namespace ProperImmersedSurfaceSlice

variable {X : Type*} [TopologicalSpace X] {A B D : Set X}

/-- The full subset of material points belonging to one connected
component of a cut. This is a subset of the source, before applying the immersion. -/
@[expose] public def materialComponent (c : ConnectedComponents A) : Set X :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

private theorem component_mem (c : ConnectedComponents A) {x : X} (h : x ∈ A) :
    x ∈ materialComponent c ↔ ConnectedComponents.mk (⟨x,h⟩ : A) = c := by
  change Subtype.val (⟨x,h⟩ : A) ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {c}) ↔ _
  rw [Subtype.val_injective.mem_set_image]
  rfl

private theorem component_mono (i : A ⊆ B) (c : ConnectedComponents A) :
    materialComponent c ⊆ materialComponent ((continuous_inclusion i).connectedComponentsMap c) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨inclusion i x,congrArg (continuous_inclusion i).connectedComponentsMap
    (show ConnectedComponents.mk x = c from hx),rfl⟩

private theorem component_closed (hA : IsClosed A) (c : ConnectedComponents A) :
    IsClosed (materialComponent c) := isClosed_componentCarrier hA c

private theorem component_disjoint (A : Set X) :
    Pairwise (fun c d : ConnectedComponents A ↦ Disjoint (materialComponent c) (materialComponent d)) :=
  pairwise_disjoint_componentCarrier A

private theorem component_cover (A : Set X) :
    (⋃ c : ConnectedComponents A, materialComponent c) = A := iUnion_componentCarrier A

private theorem open_component_part [Finite (ConnectedComponents A)]
    (hD : IsOpen D) (h : D ⊆ A) (c : ConnectedComponents A) :
    IsOpen (materialComponent c ∩ D) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp (isOpen_finite_component x)
  suffices materialComponent (ConnectedComponents.mk x) ∩ D = U ∩ D by
    rw [this]
    exact hU.inter hD
  ext z
  simp only [mem_inter_iff,and_congr_left_iff]
  intro hz
  rw [component_mem _ (h hz),ConnectedComponents.coe_eq_coe',← he]
  rfl

private theorem component_meets_of_coverage (h : CoversMaterialComponents D A)
    (c : ConnectedComponents A) : (materialComponent c ∩ D).Nonempty := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,hb⟩ := hi c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe b
  exact ⟨x.val,⟨inclusion i x,hb,rfl⟩,x.property⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
