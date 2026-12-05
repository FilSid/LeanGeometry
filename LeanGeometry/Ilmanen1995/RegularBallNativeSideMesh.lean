module

public import LeanGeometry.Ilmanen1995.GlobalMaterialSidePairPaths
public import LeanGeometry.Ilmanen1995.PhysicalPanelPathCover
public import LeanGeometry.Ilmanen1995.RegularBallIndexedClosedCut
public import LeanGeometry.Ilmanen1995.RegularBallOuterShoreCarriers
public import LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence
import LeanGeometry.Ilmanen1995.RegularBallSphereEndpointRanks
import LeanGeometry.Ilmanen1995.RegularBallSphereVertexRanks

/-! # Actual finite side incidence at a regular material radius -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set RegularBallCoordinateArrangement
open scoped unitInterval

local notation "Plane" => ℝ × ℝ

/-- The finite closed incidence and the full canonical cyclic sphere partition. -/
@[expose] public def HasConformingRegularBallNativeSideMesh
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) (r : ℝ) : Prop :=
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    ∃ D : RegularBallCoordinateArrangement S y r,
      let U := S.position ⁻¹' Metric.ball y r \ D.graph
      let X := K ⊕ Fin D.n
      ∃ (F : MaterialFaceSlitFamily U) (γ : X → ℝ → M)
        (n : X → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
        let O := Σ i, Fin (n i)
        let Γ := Sum.elim (periodicGraphEdgePath γ p) F.path
        ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i + 1) → ℝ) (k : ℕ),
          let owner := componentCarrierOwner (κ := K) D.n
          let A := Σ i, Fin (m i)
          let Inner := {e : A // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
          let Sphere := {e : A // D.isOuterSphereEdge owner F e}
          ∃ (d : RegularBallSharedChordData F k (materialSlitEdgePath Γ q))
            (C : IndexedRegularBallCut d),
            (⋃ e : Sphere, periodicGraphClosedEdge Γ q e.val) = L ∧
            let EI := (Σ f, (C.pieces f).localInnerSides) ⊕ (Σ e : Inner, d.physicalPanelRanks e.val)
            let EB := Σ e : Sphere, d.physicalPanelRanks e.val
            (⋃ e : EB, range (d.physicalPanelEdgePath ⟨e.1.val,e.2⟩)) = L ∧
            ∃ mesh : C.ClosedSideIncidence EI EB,
              (∀ (f : ConnectedComponents ↥U) (panel : d.Panel f) (t : I),
                let θ := shoreParameter (!d.shoreReversed ⟨f,panel.1,panel.2.1⟩) t
                let x := C.materialFace ⟨f,.inr (panel,1)⟩ ((closedCoordinateTriangleSide 0 t).val)
                match mesh.sides (⟨f,.inr (panel,1)⟩,0) with
                | .inl (.inl _,_) => False
                | .inl (.inr ⟨e,j⟩,_) => x = d.physicalPanelEdgePath ⟨e.val,j⟩ θ
                | .inr ⟨e,j⟩ => x = d.physicalPanelEdgePath ⟨e.val,j⟩ θ ) ∧
              (∀ e : EB, ∃ rev : Bool, ∀ t : I,
                let a := mesh.sides.symm (.inr e)
                C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
                  d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ (shoreParameter rev t)) ∧
              (Injective (fun z : EB × Ico (0 : ℝ) 1 ↦
                d.physicalPanelEdgePath ⟨z.1.1.val,z.1.2⟩ ⟨z.2.val,z.2.property.1,z.2.property.2.le⟩)) ∧
              ∃ (next : Equiv.Perm EB) (tail : EB ≃ C.BoundaryVertex),
                (∀ e : EB, (tail e).val = d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ 0 ∧
                  (tail (next e)).val = d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ 1) ∧
                ∀ (e : EB) (t : I), t.val ∈ Ioo 0 1 →
                  d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ t ∉ range C.cornerPoint

set_option maxHeartbeats 1500000 in
/-- The same regular cut and actual finite mesh, with exact closed-side
incidence, cyclic physical sphere edge parameters and a bijection
between their canonical starting points and material boundary vertices. -/
public theorem exists_regularBall_conformingNativeSideMesh
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    HasConformingRegularBallNativeSideMesh S y r := by
  unfold HasConformingRegularBallNativeSideMesh
  intro L K
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  obtain ⟨hK,β,N,hTrace,D,hC2,hFaces,F,idx,hCharts,hMin,n,p,graph,m,q,data,_,k,_,d,⟨labels⟩⟩ :=
    exists_common_chord_nodes_with_shore_labels_of_regular_ball S y hr hReg
  let B : K ⊕ Fin D.n → Set M := Sum.elim (fun i ↦ (Subtype.val ∘ β i) '' Ioc 0 (N i : ℝ))
    (fun i ↦ {x | D.score (some i) x = 0})
  let owner : K ⊕ Fin D.n → Option (Fin D.n) := componentCarrierOwner D.n
  have hImage (j : K) : (Subtype.val ∘ β j) '' Ioc 0 (N j : ℝ) =
      (Subtype.val : L → M) '' (ConnectedComponents.mk ⁻¹' {j}) := by
    rw [image_comp,(hTrace j).2.2.2.2]
  have hLevel : (⋃ j : K, (Subtype.val ∘ β j) '' Ioc 0 (N j : ℝ)) = L := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rw [hImage] at hj
      obtain ⟨z,_,rfl⟩ := hj
      exact z.property
    · intro hx
      let z : L := ⟨x,hx⟩
      refine mem_iUnion.mpr ⟨ConnectedComponents.mk z,?_⟩
      rw [hImage]
      exact ⟨z,rfl,rfl⟩
  have hOwnerCover (l : Option (Fin D.n)) :
      (⋃ j : {j // owner j = l}, B j.val) = {x | D.score l x = 0} :=
    D.componentCarrierOwner_union_eq_score_zero (fun j ↦ (Subtype.val ∘ β j) '' Ioc 0 (N j : ℝ))
      hr hLevel l
  have hOwner (j : K ⊕ Fin D.n) : B j ⊆ {x | D.score (owner j) x = 0} := by
    rw [← hOwnerCover]
    exact subset_iUnion (fun l : {l // owner l = owner j} ↦ B l.val) ⟨j,rfl⟩
  have hScoreCover (l : Option (Fin D.n)) :
      {x | D.score l x = 0} ⊆ ⋃ j : {j // owner j = l}, B j.val := (hOwnerCover l).symm.subset
  obtain ⟨bank,hBank⟩ := D.exists_nativeOuterVisitEquiv owner hOwner hScoreCover graph F data hr d labels
  obtain ⟨C⟩ := exists_indexedRegularBallCut (d := d) hr hC2 (D.chartIndex ∘ idx) hCharts hMin
  let localSide f := (C.pieces f).localSideEquiv d (C.pieces f).chordIndex
  let sides := d.nativeMaterialTriangleSideEquiv localSide Subtype.val Subtype.val bank hBank
  have hSides := d.indexedMaterialTriangles_outerSide_eq_physicalEdge C.pieces localSide
    (fun f ↦ (C.pieces f).localSideEquiv_outer d (C.pieces f).chordIndex)
    Subtype.val Subtype.val bank hBank
  have hPairs := d.nativeMaterialTriangleSideEquiv_pair C.pieces Subtype.val Subtype.val bank hBank
  have hSphere := D.iUnion_outerSphereEdges_eq_materialSphere owner hOwner hScoreCover graph F data hr
  let Sphere := {e : Σ i, Fin (m i) // D.isOuterSphereEdge owner F e}
  have hRefinedSphere :
      (⋃ e : (Σ e : Sphere, d.physicalPanelRanks e.val), range (d.physicalPanelEdgePath ⟨e.1.val,e.2⟩)) =
        L := by
    rw [d.iUnion_physicalPanelEdgePath_eq_iUnion_ranges (fun e : Sphere ↦ e.val)]
    refine Eq.trans ?_ hSphere
    refine iUnion_congr fun e ↦ ?_
    rw [← data.carrier e.val]
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  let γ := Sum.elim (fun k : K ↦ Subtype.val ∘ β k) D.coordinateCirclePeriod
  let Inner := {e : Σ i, Fin (m i) // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
  let EI := (Σ f, (C.pieces f).localInnerSides) ⊕ (Σ e : Inner, d.physicalPanelRanks e.val)
  let EB := Σ e : Sphere, d.physicalPanelRanks e.val
  have hSpherePath (e : EB) : range (d.physicalPanelEdgePath ⟨e.1.val,e.2⟩) ⊆ L := by
    rw [← hRefinedSphere]
    exact subset_iUnion (fun e : EB ↦ range (d.physicalPanelEdgePath ⟨e.1.val,e.2⟩)) e
  have hBoundary := C.nativeBoundarySide_mem_sphere Subtype.val Subtype.val bank hBank hSpherePath
  have hBoundaryRead (e : EB) : ∃ rev : Bool, ∀ t : I,
      let a := sides.symm (.inr e)
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
        d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ (shoreParameter rev t) := by
    obtain ⟨rev,_,h⟩ := C.nativeBoundarySide_read Subtype.val Subtype.val bank hBank e
    exact ⟨rev,h⟩
  let mesh : C.ClosedSideIncidence EI EB := {
    sides := sides
    boundary := hBoundary
    paired := by
      intro e
      obtain ⟨rev,hRev⟩ := hPairs e
      refine ⟨rev,fun t ↦ ?_⟩
      let a := sides.symm (.inl (e,0))
      let b := sides.symm (.inl (e,1))
      change C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
        C.materialFace b.1 (closedCoordinateTriangleSide b.2 (shoreParameter rev t)).val
      have hSideRead (a : C.Triangle × Fin 3) (u : I) :
          C.materialFace a.1 (closedCoordinateTriangleSide a.2 u).val =
            ((C.pieces a.1.1).lift a.1.2 (closedCoordinateTriangleSide a.2 u)).project.val :=
        C.material a.1.1 _ _
      exact (hSideRead a t).trans ((hRev t).trans (hSideRead b (shoreParameter rev t)).symm) }
  have hDisjoint : ∀ i j, owner i = none → owner j = none → i ≠ j → Disjoint (B i) (B j) := by
    intro i j hi hj hne
    cases i with
    | inr i => exact (Option.some_ne_none i hi).elim
    | inl i =>
      cases j with
      | inr j => exact (Option.some_ne_none j hj).elim
      | inl j =>
        change Disjoint ((Subtype.val ∘ β i) '' Ioc 0 (N i : ℝ))
          ((Subtype.val ∘ β j) '' Ioc 0 (N j : ℝ))
        rw [hImage,hImage]
        apply disjoint_left.mpr
        rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
        have h : z = w := Subtype.ext (hzx.trans hwx.symm)
        subst w
        exact hne (congrArg Sum.inl (hz.symm.trans hw))
  obtain ⟨hRanks,next,hNext⟩ := D.physicalSpherePanelRanks_endpoints owner graph F data d hDisjoint
  have hInit : Injective (fun e : EB ↦ d.physicalPanelEdgePath ⟨e.1.val,e.2⟩ 0) := by
    let z : Ico (0 : ℝ) 1 := ⟨0,le_rfl,zero_lt_one⟩
    intro e f h
    have h' : (e,z) = (f,z) := hRanks h
    exact congrArg Prod.fst h'
  obtain ⟨tail,hTail,hNoCorners⟩ := C.exists_canonicalSphereEndpointEquiv sides
    (fun e : EB ↦ d.physicalPanelEdgePath ⟨e.1.val,e.2⟩) hBoundaryRead
    (C.vertex_incident_of_closedSides mesh) hRefinedSphere hInit next hNext
  refine ⟨D,F,_,n,p,m,q,k,d,C,hSphere,hRefinedSphere,mesh,?_,hBoundaryRead,hRanks,next,tail,hTail,hNoCorners⟩
  intro f panel t
  have h := hSides f panel t
  have hp : C.materialFace ⟨f,.inr (panel,1)⟩ ((closedCoordinateTriangleSide 0 t).val) =
      ((C.pieces f).lift (.inr (panel,1)) (closedCoordinateTriangleSide 0 t)).project.val :=
    C.material f _ _
  dsimp only at h ⊢
  rw [hp]
  dsimp only [IndexedRegularBallCut.Triangle, owner] at h ⊢
  generalize hs : sides (⟨f,.inr (panel,1)⟩,0) = u at h ⊢
  rcases u with ⟨(_ | ⟨e,j⟩),b⟩ | ⟨e,j⟩ <;> exact h

set_option maxHeartbeats 1000000 in
/-- The material regular cut has a finite atlas triangle cover with
exact side labels from the physical banks of this same cut. The matched
outer triangle paths include every endpoint. The one-sided categories
come from the sphere and cover the full closed sphere level. -/
public theorem exists_regularBall_nativeSideMesh
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    let L := S.position ⁻¹' Metric.sphere y r
    let K := ConnectedComponents ↥L
    ∃ D : RegularBallCoordinateArrangement S y r,
      let U := S.position ⁻¹' Metric.ball y r \ D.graph
      let X := K ⊕ Fin D.n
      ∃ (F : MaterialFaceSlitFamily U) (γ : X → ℝ → M)
        (n : X → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ),
        let O := Σ i, Fin (n i)
        let Γ := Sum.elim (periodicGraphEdgePath γ p) F.path
        ∃ (m : O ⊕ F.Cut → ℕ) (q : ∀ i, Fin (m i + 1) → ℝ) (k : ℕ),
          let owner := componentCarrierOwner (κ := K) D.n
          let A := Σ i, Fin (m i)
          let Inner := {e : A // D.isOuterInteriorEdge owner (γ := γ) (p := p) F (q := q) e}
          let Sphere := {e : A // D.isOuterSphereEdge owner F e}
          ∃ (d : RegularBallSharedChordData F k (materialSlitEdgePath Γ q))
            (C : IndexedRegularBallCut d),
            (⋃ e : Sphere, periodicGraphClosedEdge Γ q e.val) = L ∧
            let EI := (Σ f, (C.pieces f).localInnerSides) ⊕ (Σ e : Inner, d.physicalPanelRanks e.val)
            let EB := Σ e : Sphere, d.physicalPanelRanks e.val
            (⋃ e : EB, range (d.physicalPanelEdgePath ⟨e.1.val,e.2⟩)) = L ∧
            ∃ sides : C.Triangle × Fin 3 ≃ (EI × Fin 2) ⊕ EB,
              (∀ e : EI, ∃ rev : Bool, ∀ t : I,
                let a := sides.symm (.inl (e,0))
                let b := sides.symm (.inl (e,1))
                C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
                  C.materialFace b.1 (closedCoordinateTriangleSide b.2 (shoreParameter rev t)).val) ∧
              ∀ (f : ConnectedComponents ↥U) (panel : d.Panel f) (t : I),
                let θ := shoreParameter (!d.shoreReversed ⟨f,panel.1,panel.2.1⟩) t
                let x := C.materialFace ⟨f,.inr (panel,1)⟩ ((closedCoordinateTriangleSide 0 t).val)
                match sides (⟨f,.inr (panel,1)⟩,0) with
                | .inl (.inl _,_) => False
                | .inl (.inr ⟨e,j⟩,_) => x = d.physicalPanelEdgePath ⟨e.val,j⟩ θ
                | .inr ⟨e,j⟩ => x = d.physicalPanelEdgePath ⟨e.val,j⟩ θ := by
  intro L K
  have h := exists_regularBall_conformingNativeSideMesh S y hr hReg
  unfold HasConformingRegularBallNativeSideMesh at h
  obtain ⟨D,F,γ,n,p,m,q,k,d,C,hSphere,hRefinedSphere,mesh,hRead,_,_,_⟩ := h
  exact ⟨D,F,γ,n,p,m,q,k,d,C,hSphere,hRefinedSphere,mesh.sides,mesh.paired,hRead⟩

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
