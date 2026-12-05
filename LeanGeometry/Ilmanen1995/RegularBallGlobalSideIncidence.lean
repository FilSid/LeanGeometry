module

public import LeanGeometry.Ilmanen1995.GlobalSurfaceSideIncidence
public import LeanGeometry.Ilmanen1995.PhysicalPanelSideIncidence
public import LeanGeometry.Ilmanen1995.RegularBallCorePanelMaterialSeam
public import LeanGeometry.Ilmanen1995.RegularBallMaterialTriangleCover

/-! # Physical side labels for the actual regular-ball triangle panels -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Geometry Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ

variable {M A Inner Sphere : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : A → I → M} (d : RegularBallSharedChordData F k path)

/-- A core child uses the native orientation to name its old side.
On the frontier, the rank of that side is transferred to its actual
panel through the matched inner chord. -/
public def nativeCoreFanOuterSideEquiv (f : ConnectedComponents ↥U)
    (J : SimplicialComplex ℝ Plane)
    (side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J)
    {a b : MeshFrontierEdge J → Plane} {marks : Set Plane}
    (B : NativeCoreMarkedSubdivision J side a b marks)
    (matchPanel : d.Panel f ≃ (Σ e : MeshFrontierEdge J, Fin (B.count (.inr e)))) :
    coreFanFaceIndex J side B.count ≃
      ((Σ e : MeshInteriorEdge J, Fin (B.count (.inl e))) × Fin 2) ⊕ d.Panel f :=
  (coreFanOuterSidesEquiv J side B.count B.reverseBoundary).trans
    (Equiv.sumCongr (Equiv.refl _) matchPanel.symm)

section Indexed

variable [T2Space M] [LocallyConnectedSpace M] {f : ConnectedComponents ↥U}

/-- The actual selected Cartesian mesh of a material triangle family. -/
public noncomputable abbrev IndexedMaterialTriangles.coreMesh
    (_ : d.IndexedMaterialTriangles f) := transportMeshToCartesian coreCartesian (d.C f).K

/-- Indices of the shared native child edges, core-panel seams, spokes,
panel diagonals, and normal seams within one material face. -/
public abbrev IndexedMaterialTriangles.localInnerSides
    (τ : d.IndexedMaterialTriangles f) :=
  (((Σ e : MeshInteriorEdge τ.coreMesh, Fin (τ.subdivision.count (.inl e))) ⊕ d.Panel f) ⊕
    (coreFanFaceIndex τ.coreMesh τ.coreSides τ.subdivision.count ⊕ (d.Panel f × Bool)))

/-- The stored positive core children and the two actual panel triangles
have the local incidence of the center fan and synchronized panel cycle. -/
public noncomputable def IndexedMaterialTriangles.localSideEquiv (τ : d.IndexedMaterialTriangles f)
    (matchPanel : d.Panel f ≃ coreFanCollarChordIndex τ.coreMesh τ.subdivision.count) :
    ((τ.Core ⊕ (d.Panel f × Fin 2)) × Fin 3) ≃
      (τ.localInnerSides × Fin 2) ⊕ d.Panel f :=
  ((Equiv.sumCongr τ.coreLabel (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)).prodCongr
    (Equiv.refl _)).trans
      (fanCollarSideEquiv (d.nativeCoreFanOuterSideEquiv f τ.coreMesh τ.coreSides τ.subdivision matchPanel)
        (coreFanSpokeSuccessor τ.coreMesh τ.coreSides τ.subdivision.count τ.subdivision.pos)
        (d.panelNext f))

omit [T2Space M] [LocallyConnectedSpace M] in
/-- The upper triangle's true outer side, across all panels, is the
entire range of the local exterior label. -/
public theorem IndexedMaterialTriangles.localSideEquiv_outer (τ : d.IndexedMaterialTriangles f)
    (matchPanel : d.Panel f ≃ coreFanCollarChordIndex τ.coreMesh τ.subdivision.count)
    (p : d.Panel f) :
    τ.localSideEquiv d matchPanel (.inr (p,1),0) = .inr p := by
  have h := fanCollarSideEquiv_readouts
    (d.nativeCoreFanOuterSideEquiv f τ.coreMesh τ.coreSides τ.subdivision matchPanel)
    (coreFanSpokeSuccessor τ.coreMesh τ.coreSides τ.subdivision.count τ.subdivision.pos)
    (d.panelNext f)
  exact (h.2 p).2.2.2.1

end Indexed

/-- Label all the sides of the material triangles. The local table gives
the core and ring seams; the final table glues the physical interior
shores and retains the true sphere edges. -/
public def nativeMaterialTriangleSideEquiv
    {Core LocalInner : ConnectedComponents ↥U → Type*}
    (localSide : ∀ f, (Core f ⊕ (d.Panel f × Fin 2)) × Fin 3 ≃ (LocalInner f × Fin 2) ⊕ d.Panel f)
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    ((Σ f, Core f ⊕ (d.Panel f × Fin 2)) × Fin 3) ≃
      ((((Σ f, LocalInner f) ⊕ (Σ e : Inner, d.physicalPanelRanks (inner e))) × Fin 2) ⊕
        (Σ e : Sphere, d.physicalPanelRanks (sphere e))) :=
  surfaceTriangleSideEquiv localSide (d.physicalPanelBankEquiv inner sphere bank hEdge)

/-- Every actual projected outer triangle side uses the canonical physical
child read from its global edge label. The panel triangle traverses the
local panel path backward, in addition to any physical reversal of the
original boundary visit. -/
public theorem indexedMaterialTriangles_outerSide_eq_physicalEdge
    [T2Space M] [LocallyConnectedSpace M]
    (τ : ∀ f, d.IndexedMaterialTriangles f) {LocalInner : ConnectedComponents ↥U → Type*}
    (localSide : ∀ f, ((τ f).Core ⊕ (d.Panel f × Fin 2)) × Fin 3 ≃
      (LocalInner f × Fin 2) ⊕ d.Panel f)
    (hLocal : ∀ f p, localSide f (.inr (p,1),0) = .inr p)
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1)
    (f : ConnectedComponents ↥U) (p : d.Panel f) (t : I) :
    let sides := d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge
    let γ := d.physicalPanelEdgePath
    let q := shoreParameter (!d.shoreReversed ⟨f,p.1,p.2.1⟩) t
    match sides (⟨f,.inr (p,1)⟩,0) with
    | .inl (.inl _,_) => False
    | .inl (.inr ⟨e,r⟩,_) =>
      ((τ f).lift (.inr (p,1)) (closedCoordinateTriangleSide 0 t)).project.val = γ ⟨inner e,r⟩ q
    | .inr ⟨e,r⟩ =>
      ((τ f).lift (.inr (p,1)) (closedCoordinateTriangleSide 0 t)).project.val = γ ⟨sphere e,r⟩ q := by
  intro sides γ q
  let physical := d.physicalPanelBankEquiv inner sphere bank hEdge
  have hS := surfaceTriangleSideEquiv_apply localSide physical f (.inr (p,1)) 0
  rw [hLocal] at hS
  change sides (⟨f,.inr (p,1)⟩,0) = _ at hS
  rw [hS, (τ f).outer]
  have hPath := d.panelOuterPath_eq_physicalPanelBankEquiv inner sphere bank hEdge f p (unitInterval.symm t)
  have hParam : shoreParameter (d.shoreReversed ⟨f,p.1,p.2.1⟩) (unitInterval.symm t) = q := by
    dsimp only [q]
    cases d.shoreReversed ⟨f,p.1,p.2.1⟩ <;> simp [shoreParameter]
  rw [hParam] at hPath
  change d.outerChild ⟨f,p.1,p.2.1⟩ p.2.2 (unitInterval.symm t) =
    γ (d.physicalPanelEdgeReadout inner sphere (physical ⟨f,p⟩)) q at hPath
  cases hp : physical ⟨f,p⟩ with
  | inl x =>
    obtain ⟨⟨e,r⟩,s⟩ := x
    simpa only [hp, physicalPanelEdgeReadout] using hPath
  | inr x =>
    obtain ⟨e,r⟩ := x
    simpa only [hp, physicalPanelEdgeReadout] using hPath

set_option maxHeartbeats 600000 in
/-- The global material incidence uses the same native subdivision as
the actual lift of each closed core triangle. The core-to-panel match
is extracted from the selected polygon and shared marks. Every actual
outer side reads its resulting canonical physical path. -/
public theorem exists_exact_nativeMaterialTriangleSideEquiv
    [T2Space M] [LocallyConnectedSpace M]
    (τ : ∀ f, d.IndexedMaterialTriangles f)
    (inner : Inner → A) (sphere : Sphere → A)
    (bank : (Σ f, Fin (d.length f)) ≃ (Inner × Bool) ⊕ Sphere)
    (hEdge : ∀ v, Sum.elim (inner ∘ Prod.fst) sphere (bank v) = (d.dart v.1 v.2).1) :
    let T := Σ f, (τ f).Core ⊕ (d.Panel f × Fin 2)
    let EI := (Σ f, (τ f).localInnerSides) ⊕ (Σ e : Inner, d.physicalPanelRanks (inner e))
    let EB := Σ e : Sphere, d.physicalPanelRanks (sphere e)
    ∃ sides : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB, ∀ (f : ConnectedComponents ↥U) (p : d.Panel f) (t : I),
      let γ := d.physicalPanelEdgePath
      let q := shoreParameter (!d.shoreReversed ⟨f,p.1,p.2.1⟩) t
      match sides (⟨f,.inr (p,1)⟩,0) with
      | .inl (.inl _,_) => False
      | .inl (.inr ⟨e,r⟩,_) =>
        ((τ f).lift (.inr (p,1)) (closedCoordinateTriangleSide 0 t)).project.val = γ ⟨inner e,r⟩ q
      | .inr ⟨e,r⟩ =>
        ((τ f).lift (.inr (p,1)) (closedCoordinateTriangleSide 0 t)).project.val = γ ⟨sphere e,r⟩ q := by
  classical
  intro T EI EB
  let matchPanel (f : ConnectedComponents ↥U) := (τ f).chordIndex
  let localSide f := (τ f).localSideEquiv d (matchPanel f)
  refine ⟨d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge,?_⟩
  intro f p t
  have h := d.indexedMaterialTriangles_outerSide_eq_physicalEdge τ localSide
    (fun f ↦ (τ f).localSideEquiv_outer d (matchPanel f)) inner sphere bank hEdge f p t
  dsimp only at h ⊢
  generalize hs : d.nativeMaterialTriangleSideEquiv localSide inner sphere bank hEdge
    (⟨f,.inr (p,1)⟩,0) = u at h ⊢
  rcases u with ⟨(_ | ⟨e,r⟩),b⟩ | ⟨e,r⟩ <;> exact h

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
