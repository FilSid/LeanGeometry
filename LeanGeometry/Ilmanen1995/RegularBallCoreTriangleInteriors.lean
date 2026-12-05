module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialTriangleCover
import LeanGeometry.Ilmanen1995.TriangleCenterFanIncidence
import all LeanGeometry.Ilmanen1995.PlanarMeshVertexFan

/-! # Disjoint actual interiors of the marked material core triangles -/

namespace LeanGeometry.Ilmanen1995

open Function Geometry Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

private theorem interior_planar_segment_eq_empty (a b : Plane) :
    interior (segment ℝ a b) = ∅ := by
  rw [← convexHull_pair,← not_nonempty_iff_eq_empty,interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have h : ({a,b} : Set Plane).encard ≤ Module.finrank ℝ Plane := by
    simpa [Module.finrank_prod,one_add_one_eq_two] using (encard_insert_le ({b} : Set Plane) a)
  simpa only [id_eq,image_id'] using
    affineSpan_image_ne_top_of_encard_le_finrank ℝ (finite_singleton b |>.insert a) h (id : Plane → Plane)

namespace NativeCoreMarkedSubdivision

variable {J : SimplicialComplex ℝ Plane}
  {side : PlanarMeshFace J × Fin 3 ≃ (MeshInteriorEdge J × Fin 2) ⊕ MeshFrontierEdge J}
  {a b : MeshFrontierEdge J → Plane} {marks : Set Plane}
  (B : NativeCoreMarkedSubdivision J side a b marks)

/-- Different actual fan triangles have disjoint open images. Within
one parent their closed intersections are a spoke or a vertex. Across
different parents the parent simplicial interiors are already disjoint. -/
public theorem markedFanTriangleMap_disjoint_interiors (w : Plane) (hx : 0 < w.1)
    (hy : 0 < w.2) (hxy : w.1+w.2 < 1) :
    Pairwise (Disjoint on fun j ↦ B.markedFanTriangleMap w j '' interior Δ) := by
  classical
  let q (s : PlanarMeshFace J) := planarMeshTriangle (fun k ↦ (planarMeshPositiveVertices J s k).val)
  let V (j : coreFanFaceIndex J side B.count) : Fin 3 → Plane :=
    ![q j.1 w,
      q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.castSucc)),
      q j.1 (coordinateTriangleEdge j.2.1 (B.localNode (j.1,j.2.1) j.2.2.succ))]
  let A := B.markedFanTriangleMap w
  have hCross (j : coreFanFaceIndex J side B.count) :
      0 < planarEdgeCross (V j 1 - V j 0) (V j 2 - V j 0) := by
    have h := (B.nativeFace_fan j.1 w hx hy hxy).2.1 j.2 (0,0)
    change 0 < (Module.Basis.finTwoProd ℝ).det
      ![fderiv ℝ (planarMeshTriangle (V j)) (0,0) (1,0),
        fderiv ℝ (planarMeshTriangle (V j)) (0,0) (0,1)] at h
    rwa [basis_det_fderiv_planarMeshTriangle] at h
  have hOpen (j : coreFanFaceIndex J side B.count) : IsOpen (A j '' interior Δ) :=
    (planarMeshTriangleHomeomorph (V j) (hCross j)).isOpenMap _ isOpen_interior
  have hInside (j : coreFanFaceIndex J side B.count) :
      A j '' interior Δ ⊆ interior (convexHull ℝ (j.1.val : Set Plane)) := by
    apply interior_maximal _ (hOpen j)
    have h := (B.nativeFace_fan j.1 w hx hy hxy).1
    refine (image_mono interior_subset).trans ?_
    intro x hxA
    rw [← h]
    exact mem_iUnion.mpr ⟨j.2,hxA⟩
  rintro ⟨s,j⟩ ⟨t,k⟩ hJK
  by_cases hst : s = t
  · subst t
    have hjk : j ≠ k := fun h ↦ hJK (congrArg (Sigma.mk s) h)
    let n (i : Fin 3) := B.count (meshCoreSideEdge J (side (s,i)))
    let p (i : Fin 3) := B.localNode (s,i)
    have hMeet := planarTriangle_centerFan_inter
      (fun i ↦ (planarMeshPositiveVertices J s i).val) (planarMeshPositiveVertices_cross_pos J s)
      w hx hy hxy n (fun i ↦ B.pos (meshCoreSideEdge J (side (s,i)))) p
      (fun i ↦ B.localNode_ordered (s,i)) (fun i ↦ (B.localNode_endpoints (s,i)).1)
      (fun i ↦ (B.localNode_endpoints (s,i)).2) j k hjk
    have hEmpty : interior (A ⟨s,j⟩ '' Δ ∩ A ⟨s,k⟩ '' Δ) = ∅ := by
      rw [show A ⟨s,j⟩ '' Δ ∩ A ⟨s,k⟩ '' Δ = _ from hMeet]
      split_ifs <;> simp only [interior_planar_segment_eq_empty,interior_singleton]
    apply disjoint_left.mpr
    intro x hxj hxk
    have hx : x ∈ interior (A ⟨s,j⟩ '' Δ ∩ A ⟨s,k⟩ '' Δ) :=
      interior_maximal (inter_subset_inter (image_mono interior_subset) (image_mono interior_subset))
        ((hOpen ⟨s,j⟩).inter (hOpen ⟨s,k⟩)) ⟨hxj,hxk⟩
    rwa [hEmpty] at hx
  · exact (disjoint_interior_planarMesh_faces J s.property.1 t.property.1 s.property.2 t.property.2
      (fun he ↦ hst (Subtype.ext he))).mono (hInside ⟨s,j⟩) (hInside ⟨t,k⟩)

end NativeCoreMarkedSubdivision

namespace RegularBallSharedChordData.IndexedMaterialTriangles

variable {M A : Type*} [TopologicalSpace M]
  {U : Set M} {F : MaterialFaceSlitFamily U} {k : ℕ} {path : A → I → M}
  {d : RegularBallSharedChordData F k path} {f : ConnectedComponents ↥U}

/-- The actual lifted core triangles have pairwise disjoint interiors
on the same cut-open face, through its recorded fan labels and chart. -/
public theorem disjoint_liftedCore_interiors (τ : d.IndexedMaterialTriangles f) :
    Pairwise (Disjoint on fun i : τ.Core ↦
      τ.lift (.inl i) '' {z : Δ | z.val ∈ interior Δ}) := by
  have hDis := τ.subdivision.markedFanTriangleMap_disjoint_interiors
    (1/3,1/3) (by norm_num) (by norm_num) (by norm_num)
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
  have h : τ.chart (.inl i) x.val = τ.chart (.inl j) y.val := by
    rw [τ.readout (.inl i) x,τ.readout (.inl j) y,hEq]
  rw [τ.coreFanReadout i x.val x.property,τ.coreFanReadout j y.val y.property] at h
  exact disjoint_left.mp (hDis (τ.coreLabel.injective.ne hij))
    ⟨x.val,hx,rfl⟩ ⟨y.val,hy,h.symm⟩

end RegularBallSharedChordData.IndexedMaterialTriangles

end LeanGeometry.Ilmanen1995
