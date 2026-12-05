module

public import LeanGeometry.Ilmanen1995.NativeMarkedCoreTriangles
public import LeanGeometry.Ilmanen1995.RegularBallNativeCoreFan
import LeanGeometry.Ilmanen1995.CartesianPolygonMeshCharts
import all LeanGeometry.Ilmanen1995.PlanarMeshVertexFan

/-! # The actual marked center fan lifts to the material core -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open Function Geometry Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- Lift the center fans built from the supplied subdivision of the same
actual marked core. This preserves the subdivision used by the collar
pairing, including the identity of every frontier child. -/
public theorem exists_nativeMaterialCoreFan_of_subdivision
    {M E : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] [T2Space M]
    {U : Set M} {F : MaterialFaceSlitFamily U}
    {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
    (f : ConnectedComponents ↥U) (hA : IsOpen (F.finalFace f))
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1)
    (side : PlanarMeshFace (transportMeshToCartesian coreCartesian (d.C f).K) × Fin 3 ≃
      (MeshInteriorEdge (transportMeshToCartesian coreCartesian (d.C f).K) × Fin 2) ⊕
        MeshFrontierEdge (transportMeshToCartesian coreCartesian (d.C f).K))
    (a b : MeshFrontierEdge (transportMeshToCartesian coreCartesian (d.C f).K) → Plane)
    (B : NativeCoreMarkedSubdivision _ side a b (coreCartesian '' d.nativeCorePhysicalMarks f)) :
  let C := d.C f
  let J := transportMeshToCartesian coreCartesian C.K
  let N (s : PlanarMeshFace J) (i : Fin 3) := B.count (meshCoreSideEdge J (side (s,i)))
  let Child := Σ s : PlanarMeshFace J, Σ i : Fin 3, Fin (N s i)
  let Q (s : PlanarMeshFace J) := planarMeshTriangle (fun j ↦ (planarMeshPositiveVertices J s j).val)
  let V (j : Child) : Fin 3 → Plane :=
    ![Q j.1 w,
      Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.castSucc)),
      Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.succ))]
  let A (j : Child) := planarMeshTriangle (V j)
  ∃ L : Child → Δ → MaterialCutOpen (F.finalFace f),
    (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)]) ∧
    (∀ j, IsClosedEmbedding (L j)) ∧
    (⋃ j, range (L j)) = C.track.core ∧
    (∀ j z, coreCartesian (complexToSchoenfliesPlane
      (F.chart f (L j z).project.val)) = A j z.val) ∧
    (∀ j l z y, L j z = L l y ↔ A j z.val = A l y.val) ∧
    ∀ j z t, L j z = C.track.annulus (t,1) ↔
      A j z.val = coreCartesian (C.track.e.symm (t,C.track.mesh.height t)) := by
  intro C J N Child Q V A
  let O (s : PlanarMeshFace J) (j : Σ i : Fin 3, Fin (N s i)) := A ⟨s,j⟩
  have hFan (s : PlanarMeshFace J) :
      (⋃ j, O s j '' Δ) = convexHull ℝ (s.val : Set Plane) ∧
      ∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
        ![fderiv ℝ (O s j) z (1,0),fderiv ℝ (O s j) z (0,1)] := by
    obtain ⟨hCover,hPos,_,_⟩ := B.nativeFace_fan s w hx hy hxy
    exact ⟨hCover,hPos⟩
  have hApos (j : Child) (z : Plane) : 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)] := (hFan j.1).2 j.2 z
  have hJpure := (transportMeshToCartesian_frontier_data coreCartesian C.K C.finite C.pure).2.1
  have hJ : (⋃ j, A j '' Δ) = J.space := by
    have h : (⋃ j, A j '' Δ) = ⋃ s : PlanarMeshFace J, ⋃ j, O s j '' Δ := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨j,hj⟩ ↦ ⟨j.1,j.2,hj⟩,fun ⟨s,j,hj⟩ ↦ ⟨⟨s,j⟩,hj⟩⟩
    rw [h,← iUnion_planarMeshTriangle_eq_space_of_pure J hJpure]
    congr with s
    rw [(hFan s).1,planarMeshTriangle_image_eq_mesh_face J s.property.1 (planarMeshPositiveVertices J s)]
  let D (j : Child) := coreCartesian.symm ∘ A j
  have hCover : (⋃ j, D j '' Δ) = C.K.space := by
    simp only [D,image_comp,← image_iUnion,hJ]
    rw [transportMeshToCartesian_space, image_image]
    simp
  have hEmb (j : Child) : IsClosedEmbedding (fun z : Δ ↦ D j z.val) := by
    have hPos := hApos j 0
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle (V j)) 0 (1,0),
        fderiv ℝ (planarMeshTriangle (V j)) 0 (0,1)] at hPos
    rw [basis_det_fderiv_planarMeshTriangle] at hPos
    let P := planarMeshTriangleHomeomorph (V j) hPos
    let : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_standardCoordinateTriangle
    exact (coreCartesian.symm.continuous.comp (P.continuous.comp continuous_subtype_val)).isClosedEmbedding
      (coreCartesian.symm.injective.comp (P.injective.comp Subtype.val_injective))
  obtain ⟨L,hL,hLC,hRead,hEq,hRing⟩ := C.exists_coreTriangleLifts hA D hEmb hCover
  refine ⟨L,hApos,hL,hLC,?_,?_,?_⟩
  · intro i z
    rw [hRead i z]
    exact coreCartesian.apply_symm_apply _
  · intro j l z y
    rw [hEq]
    exact coreCartesian.symm.injective.eq_iff
  · intro j z t
    rw [hRing]
    change coreCartesian.symm (A j z.val) = C.track.e.symm (t,C.track.mesh.height t) ↔ _
    exact coreCartesian.symm_apply_eq


/-- The positively oriented center fans of the selected polygonal core
are closed material embeddings. Their union is exactly that core and the
ring tests use the original annulus, with the same marked chord geometry. -/
public theorem exists_nativeMaterialCoreFan
    {M E : Type*} [TopologicalSpace M] [LocallyConnectedSpace M] [T2Space M]
    {U : Set M} {F : MaterialFaceSlitFamily U}
    {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
    (f : ConnectedComponents ↥U) (hA : IsOpen (F.finalFace f))
    (w : Plane) (hx : 0 < w.1) (hy : 0 < w.2) (hxy : w.1+w.2 < 1) :
    let C := d.C f
    let J := transportMeshToCartesian coreCartesian C.K
    ∃ side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J,
      ∃ a b : MeshFrontierEdge J → Plane,
        (∀ i j, planarMeshSideEndpoints J (side.symm (.inl (i,j))) = i.val) ∧
        (∀ i, planarMeshSideEndpoints J (side.symm (.inr i)) = {a i,b i}) ∧
        ∃ B : NativeCoreMarkedSubdivision J side a b (coreCartesian '' d.nativeCorePhysicalMarks f),
          let N (s : PlanarMeshFace J) (i : Fin 3) := B.count (meshCoreSideEdge J (side (s,i)))
          let Child := Σ s : PlanarMeshFace J, Σ i : Fin 3, Fin (N s i)
          let Q (s : PlanarMeshFace J) := planarMeshTriangle (fun j ↦ (planarMeshPositiveVertices J s j).val)
          let V (j : Child) : Fin 3 → Plane :=
            ![Q j.1 w,
              Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.castSucc)),
              Q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.succ))]
          let A (j : Child) := planarMeshTriangle (V j)
          ∃ L : Child → Δ → MaterialCutOpen (F.finalFace f),
            (∀ j z, 0 < (Module.Basis.finTwoProd ℝ).det
              ![fderiv ℝ (A j) z (1,0),fderiv ℝ (A j) z (0,1)]) ∧
            (∀ j, IsClosedEmbedding (L j)) ∧
            (⋃ j, range (L j)) = C.track.core ∧
            (∀ j z, coreCartesian (complexToSchoenfliesPlane
              (F.chart f (L j z).project.val)) = A j z.val) ∧
            (∀ j l z y, L j z = L l y ↔ A j z.val = A l y.val) ∧
            ∀ j z t, L j z = C.track.annulus (t,1) ↔
              A j z.val = coreCartesian (C.track.e.symm (t,C.track.mesh.height t)) := by
  intro C J
  obtain ⟨side,a,b,hSideI,hSideB,⟨B⟩⟩ := d.exists_nativeCoreFanSubdivision f
  refine ⟨side,a,b,hSideI,hSideB,B,?_⟩
  exact d.exists_nativeMaterialCoreFan_of_subdivision f hA w hx hy hxy side a b B

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
