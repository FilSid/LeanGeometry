module

public import LeanGeometry.Ilmanen1995.RegularBallCommonChordNodes
public import LeanGeometry.Ilmanen1995.NativeCoreMarkedSubdivision
public import LeanGeometry.Ilmanen1995.NativeCoreNestedChordChildren
import all LeanGeometry.Ilmanen1995.MeshCollarSideGluing

/-! # Actual common-parameter nodes in a selected polygonal core -/

namespace LeanGeometry.Ilmanen1995.RegularBallSharedChordData

open AffineMap Function Geometry Set Topology Schoenflies
open scoped unitInterval

local notation "Q" => Schoenflies.Plane

variable {M E : Type*} [TopologicalSpace M] {U : Set M} {F : MaterialFaceSlitFamily U}
  {k : ℕ} {path : E → I → M} (d : RegularBallSharedChordData F k path)
  (f : ConnectedComponents ↥U)

/-- The physical marked points of exactly the selected core. Each is
the affine point at one of this face's synchronized inner fractions. -/
@[expose] public noncomputable def nativeCorePhysicalMarks : Set Q :=
  ⋃ e : Fin (d.length f) × Fin k,
    let C := d.C f
    let i := nativeChordIndex C.track.size e.1 e.2
    let P := C.track.mesh.polygon
    range (fun j ↦ lineMap (P.vertex i) (P.vertex (i+1))
      (d.nodes.inner ⟨f,e⟩ j).val)

public theorem nativeCorePhysicalMarks_finite : (d.nativeCorePhysicalMarks f).Finite :=
  finite_iUnion fun _ ↦ finite_range _

/-- Every common mark is on the true boundary of the same selected
core, including when the same physical vertex is collected twice. -/
public theorem nativeCorePhysicalMarks_subset_frontier :
    d.nativeCorePhysicalMarks f ⊆ frontier (d.C f).K.space := by
  classical
  intro x hx
  rw [nativeCorePhysicalMarks] at hx
  obtain ⟨e,j,rfl⟩ := mem_iUnion.mp hx
  let C := d.C f
  let i := nativeChordIndex C.track.size e.1 e.2
  have h : lineMap (C.track.mesh.polygon.vertex i) (C.track.mesh.polygon.vertex (i+1))
      (d.nodes.inner ⟨f,e⟩ j).val ∈ C.track.mesh.polygon.edge i :=
    lineMap_mem_segment ℝ _ _ (d.nodes.inner ⟨f,e⟩ j).property
  exact C.frontier.symm ▸ subset_iUnion C.track.mesh.polygon.edge i h

/-- Along each original native chord, the synchronized fractions
include all actual triangulation vertices on that chord. -/
public theorem nativeChordVertexFractions_subset_commonNodes
    (e : Fin (d.length f) × Fin k) :
    let C := d.C f
    let i := nativeChordIndex C.track.size e.1 e.2
    let P := C.track.mesh.polygon
    {t ∈ Icc (0 : ℝ) 1 | lineMap (P.vertex i) (P.vertex (i+1)) t ∈ C.K.vertices} ⊆
      range (fun j ↦ (d.nodes.inner ⟨f,e⟩ j).val) := by
  intro C i P t ht
  let arc := C.chord e.1 e.2
  have h := arc.nodes_iff (⟨t,ht.1⟩ : I)
  simp only [] at h
  rw [arc.polygon_read t] at h
  have ht' : (⟨t,ht.1⟩ : I) ∈ arc.nodes := h.mpr ht.2
  obtain ⟨j,hj⟩ := d.nodes.marks_subset_inner ⟨f,e⟩ ht'
  exact ⟨j,congrArg Subtype.val hj⟩

/-- A common child of the original physical chord lies entirely on a
unique old frontier edge of the very same selected native core. Both
endpoints may be newly introduced, but every old core vertex was
included before the synchronized intervals were formed. -/
public theorem commonChordChild_existsUnique_nativeEdge
    (e : Fin (d.length f) × Fin k)
    (j : Fin (d.nodes.count (physicalRefinedEdge (d.dart f e.1) e.2))) :
    let C := d.C f
    let i := nativeChordIndex C.track.size e.1 e.2
    let P := C.track.mesh.polygon
    let q (r : ℝ) := lineMap (P.vertex i) (P.vertex (i+1)) r
    let L := (d.nodes.inner ⟨f,e⟩ j.castSucc).val
    let R := (d.nodes.inner ⟨f,e⟩ j.succ).val
    ∃! s : MeshFrontierEdge C.K, segment ℝ (q L) (q R) ⊆ convexHull ℝ (s.val : Set Q) := by
  intro C i P q L R
  let arc := C.chord e.1 e.2
  let r (u : Fin (d.nodes.count (physicalRefinedEdge (d.dart f e.1) e.2)+1)) :=
    (d.nodes.inner ⟨f,e⟩ u).val
  have hR : StrictMono r := d.nodes.inner_increasing ⟨f,e⟩
  have hRI : range r ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨u,rfl⟩
    exact (d.nodes.inner ⟨f,e⟩ u).property
  obtain ⟨n,p,hn,hp,h₀,h₁,hMarks,hEdges,hCover⟩ := arc.coarse_children
  have hSubset : range p ⊆ range r := by
    rw [hMarks]
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨u,hu⟩ := d.nodes.marks_subset_inner ⟨f,e⟩ ht
    exact ⟨u,congrArg Subtype.val hu⟩
  obtain ⟨u,hu,_⟩ := orderedChordChild_existsUnique_parent hn hp hR h₀ h₁ hRI hSubset j
  let A := p u.castSucc
  let B := p u.succ
  have hAB : A < B := hp Fin.castSucc_lt_succ
  have hLR : L < R := hR Fin.castSucc_lt_succ
  have hLA : A ≤ L := (hu ⟨le_rfl,hLR.le⟩).1
  have hRB : R ≤ B := (hu ⟨hLR.le,le_rfl⟩).2
  have hEdge : ({q A,q B} : Finset Q) ∈ C.K.faces := hEdges u
  have hNe : q A ≠ q B := (lineMap_injective ℝ (P.vertex_ne_succ i)).ne hAB.ne
  have hHull : convexHull ℝ ((({q A,q B} : Finset Q) : Set Q)) = segment ℝ (q A) (q B) := by
    rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair]
  have hF : convexHull ℝ ((({q A,q B} : Finset Q) : Set Q)) ⊆ frontier C.K.space := by
    rw [hHull,C.frontier]
    have hCoarse : segment ℝ (q A) (q B) ⊆ P.edge i := by
      rw [hCover]
      change segment ℝ (q A) (q B) ⊆ ⋃ j : Fin n, segment ℝ (q (p j.castSucc)) (q (p j.succ))
      exact subset_iUnion (fun j : Fin n ↦ segment ℝ (q (p j.castSucc)) (q (p j.succ))) u
    exact hCoarse.trans (subset_iUnion P.edge i)
  let s : MeshFrontierEdge C.K := ⟨{q A,q B},hEdge,Finset.card_pair hNe,hF⟩
  have hIn : segment ℝ (q L) (q R) ⊆ convexHull ℝ (s.val : Set Q) := by
    change segment ℝ ((lineMap (P.vertex i) (P.vertex (i+1))) L)
        ((lineMap (P.vertex i) (P.vertex (i+1))) R) ⊆ _
    rw [show convexHull ℝ (s.val : Set Q) = segment ℝ (q A) (q B) from hHull]
    change _ ⊆ segment ℝ ((lineMap (P.vertex i) (P.vertex (i+1))) A)
      ((lineMap (P.vertex i) (P.vertex (i+1))) B)
    rw [← image_segment ℝ _ L R,← image_segment ℝ _ A B,segment_eq_Icc hLR.le,segment_eq_Icc hAB.le]
    exact image_mono hu
  refine ⟨s,hIn,?_⟩
  intro t ht
  let x := (L+R)/2
  have hx : x ∈ Ioo L R := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
  have hQ : q x ∈ openSegment ℝ (q A) (q B) := by
    change (lineMap (P.vertex i) (P.vertex (i+1))) x ∈
      openSegment ℝ ((lineMap (P.vertex i) (P.vertex (i+1))) A)
        ((lineMap (P.vertex i) (P.vertex (i+1))) B)
    rw [← image_openSegment ℝ,openSegment_eq_Ioo hAB]
    exact mem_image_of_mem _ ⟨hLA.trans_lt hx.1,hx.2.trans_le hRB⟩
  have hQT : q x ∈ convexHull ℝ (t.val : Set Q) := ht (by
    change (lineMap (P.vertex i) (P.vertex (i+1))) x ∈
      segment ℝ ((lineMap (P.vertex i) (P.vertex (i+1))) L)
        ((lineMap (P.vertex i) (P.vertex (i+1))) R)
    rw [← image_segment ℝ,segment_eq_Icc hLR.le]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hx))
  obtain ⟨z,hz,hez⟩ := (openSegment_eq_image_lineMap ℝ (q A) (q B)).subset hQ
  have hSub := edge_pair_from_interior_inter C.K hNe hEdge t.property.1 hz (hez.symm ▸ hQT)
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hSub
    (by rw [Finset.card_pair hNe,t.property.2.1])).symm

end LeanGeometry.Ilmanen1995.RegularBallSharedChordData
