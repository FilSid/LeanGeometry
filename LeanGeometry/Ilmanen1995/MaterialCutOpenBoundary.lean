module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenInterior

/-! # The genuine boundary of a cut-open material face -/

namespace LeanGeometry.Ilmanen1995.MaterialCutOpen

open Function Set Topology
open scoped Topology

variable {M : Type*} [TopologicalSpace M] {A : Set M}

/-- The boundary retains all side germs over the physical material frontier. -/
@[expose] public def boundary (A : Set M) : Set (MaterialCutOpen A) :=
  {p | p.project.val ∈ frontier A}

public theorem isClosed_boundary : IsClosed (boundary A) :=
  isClosed_frontier.preimage (continuous_subtype_val.comp continuous_project)

/-- For an open face, the boundary is exactly the complement of the
embedded original material interior. -/
public theorem boundary_eq_compl_range_ofInterior [LocallyConnectedSpace M] (hA : IsOpen A) :
    boundary A = (range (ofInterior hA))ᶜ := by
  rw [range_ofInterior]
  ext p
  change p.project.val ∈ frontier A ↔ p.project.val ∉ A
  rw [hA.frontier_eq]
  exact ⟨And.right,fun h ↦ ⟨p.project.property,h⟩⟩

/-- The material projection on the cut-open boundary. -/
@[expose] public def projectBoundary (p : ↥(boundary A)) : ↥(frontier A) :=
  ⟨p.val.project.val,p.property⟩

public theorem continuous_projectBoundary :
    Continuous (projectBoundary : ↥(boundary A) → ↥(frontier A)) :=
  (continuous_subtype_val.comp (continuous_project.comp continuous_subtype_val)).subtype_mk _

/-- The boundary is compact when the cut-open face is compact. -/
public theorem isCompact_boundary [CompactSpace (MaterialCutOpen A)] :
    IsCompact (boundary A) := isClosed_boundary.isCompact

/-- If every physical point has a side germ, the boundary projects onto
the full physical frontier. -/
public theorem surjective_projectBoundary
    (hSurj : Surjective (project : MaterialCutOpen A → ↥(closure A))) :
    Surjective (projectBoundary : ↥(boundary A) → ↥(frontier A)) := by
  intro x
  obtain ⟨p,hp⟩ := hSurj ⟨x.val,frontier_subset_closure x.property⟩
  have hp' : p.project.val = x.val := congrArg Subtype.val hp
  have hFront : p.project.val ∈ frontier A := hp'.symm ▸ x.property
  exact ⟨⟨p,hFront⟩,Subtype.ext hp'⟩

/-- Every genuine centered bank over a physical frontier point defines
a distinct point of the cut-open boundary above that exact point. -/
public noncomputable def projectBoundaryFiberEquivBank (x : ↥(frontier A)) {ι : Type}
    (B : MaterialCenteredBankFamily A x.val ι) :
    {p : ↥(boundary A) // projectBoundary p = x} ≃ ι := by
  let x' : ↥(closure A) := ⟨x.val,frontier_subset_closure x.property⟩
  have e : {p : ↥(boundary A) // projectBoundary p = x} ≃
      {p : MaterialCutOpen A // p.project = x'} :=
    { toFun := fun p ↦ ⟨p.val.val,Subtype.ext
        (congrArg (fun z : ↥(frontier A) ↦ z.val) p.property)⟩
      invFun := fun p ↦ by
        have hp : p.val.project.val = x.val := congrArg Subtype.val p.property
        have hFront : p.val.project.val ∈ frontier A := hp.symm ▸ x.property
        exact ⟨⟨p.val,hFront⟩,Subtype.ext hp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.trans (projectFiberEquivBank x' B)

end LeanGeometry.Ilmanen1995.MaterialCutOpen
