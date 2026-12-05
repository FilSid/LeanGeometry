module

public import LeanGeometry.Ilmanen1995.PlanarMeshEdgeBoundary
import Mathlib.Analysis.Convex.Topology
import Mathlib.SetTheory.Cardinal.Finite

/-! # Native side occurrences of triangular faces in a planar mesh -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set

local notation "Plane" => ℝ × ℝ

/-- The actual triangular faces of a planar geometric complex. -/
public abbrev PlanarMeshFace (K : SimplicialComplex ℝ Plane) :=
  {s : Finset Plane // s ∈ K.faces ∧ s.card = 3}

/-- One positive geometric vertex order for each actual triangular face. -/
public noncomputable def planarMeshPositiveVertices (K : SimplicialComplex ℝ Plane)
    (s : PlanarMeshFace K) : Fin 3 ≃ s.val :=
  (exists_positive_ordered_planar_mesh_face K s.property.1 s.property.2).choose

public theorem planarMeshPositiveVertices_cross_pos (K : SimplicialComplex ℝ Plane)
    (s : PlanarMeshFace K) :
    let v := planarMeshPositiveVertices K s
    0 < planarEdgeCross ((v 1).val - (v 0).val) ((v 2).val - (v 0).val) :=
  (exists_positive_ordered_planar_mesh_face K s.property.1 s.property.2).choose_spec

/-- The actual unordered material endpoints of a positively ordered face side. -/
@[expose] public noncomputable def planarMeshSideEndpoints (K : SimplicialComplex ℝ Plane)
    [DecidableEq Plane] (s : PlanarMeshFace K × Fin 3) : Finset Plane :=
  {(planarMeshPositiveVertices K s.1 s.2).val, (planarMeshPositiveVertices K s.1 (finRotate 3 s.2)).val}

/-- A face-side occurrence in the fiber of a genuine undirected mesh edge. -/
public abbrev PlanarMeshEdgeOccurrence (K : SimplicialComplex ℝ Plane) [DecidableEq Plane]
    (e : Finset Plane) :=
  {p : PlanarMeshFace K × Fin 3 // planarMeshSideEndpoints K p = e}

private theorem edge_endpoints_subset (K : SimplicialComplex ℝ Plane) [DecidableEq Plane]
    (s : PlanarMeshFace K) (i : Fin 3) :
    planarMeshSideEndpoints K (s,i) ⊆ s.val := by
  intro z hz
  change z ∈ {_,_} at hz
  rw [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact (planarMeshPositiveVertices K s i).property
  · exact (planarMeshPositiveVertices K s (finRotate 3 i)).property

/-- Distinct local edges of one triangle have distinct unordered endpoints. -/
public theorem injective_planarMeshSideEndpoints (K : SimplicialComplex ℝ Plane) [DecidableEq Plane]
    (s : PlanarMeshFace K) : Injective (fun i : Fin 3 ↦ planarMeshSideEndpoints K (s,i)) := by
  let v : Fin 3 ↪ Plane :=
    (planarMeshPositiveVertices K s).toEmbedding.trans (Function.Embedding.subtype _)
  have hIndex : Injective (fun i : Fin 3 ↦ ({i,finRotate 3 i} : Finset (Fin 3))) := by decide
  intro i j h
  apply hIndex
  apply Finset.map_injective v
  simpa only [Finset.map_insert, Finset.map_singleton, v, planarMeshSideEndpoints,
    Function.Embedding.trans_apply, Function.Embedding.subtype_apply, Equiv.toEmbedding_apply] using h

/-- Any pair of distinct vertices of a face is one of its local edges. -/
public theorem exists_planarMeshSideEndpoints_eq_pair (K : SimplicialComplex ℝ Plane) [DecidableEq Plane]
    (s : PlanarMeshFace K) {a b : Plane} (hab : a ≠ b) (h : ({a,b} : Finset Plane) ⊆ s.val) :
    ∃ i : Fin 3, planarMeshSideEndpoints K (s,i) = {a,b} := by
  let v := planarMeshPositiveVertices K s
  let i := v.symm ⟨a,h (Finset.mem_insert_self _ _)⟩
  let j := v.symm ⟨b,h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have ha : (v i).val = a := congrArg Subtype.val (v.apply_symm_apply _)
  have hb : (v j).val = b := congrArg Subtype.val (v.apply_symm_apply _)
  have hij : i ≠ j := by
    intro he
    exact hab (ha.symm.trans (he ▸ hb))
  have hIndex : ∀ i j : Fin 3, i ≠ j → j = finRotate 3 i ∨ i = finRotate 3 j := by decide
  rcases hIndex i j hij with hIndex | hIndex
  · refine ⟨i,?_⟩
    change ({(v i).val,(v (finRotate 3 i)).val} : Finset Plane) = {a,b}
    rw [← hIndex, ha, hb]
  · refine ⟨j,?_⟩
    change ({(v j).val,(v (finRotate 3 j)).val} : Finset Plane) = {a,b}
    rw [← hIndex, hb, ha, Finset.pair_comm]

/-- Each actual incident triangular face contributes precisely one positively
ordered side occurrence to the fiber of an unordered edge. -/
@[expose] public noncomputable def planarMeshEdgeOccurrenceEquivIncidentFace
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b) :
    PlanarMeshEdgeOccurrence K {a,b} ≃ {s : PlanarMeshFace K // ({a,b} : Finset Plane) ⊆ s.val} := by
  let f (p : PlanarMeshEdgeOccurrence K {a,b}) :
      {s : PlanarMeshFace K // ({a,b} : Finset Plane) ⊆ s.val} :=
    ⟨p.val.1, by simpa only [← p.property] using edge_endpoints_subset K p.val.1 p.val.2⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have hs : p.val.1 = q.val.1 := congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext hs
    apply injective_planarMeshSideEndpoints K p.val.1
    have hSide := p.property.trans q.property.symm
    change planarMeshSideEndpoints K (p.val.1,p.val.2) =
      planarMeshSideEndpoints K (q.val.1,q.val.2) at hSide
    rwa [← hs] at hSide
  · intro s
    obtain ⟨i, hi⟩ := exists_planarMeshSideEndpoints_eq_pair K s.val hab s.property
    exact ⟨⟨(s.val,i),hi⟩, rfl⟩

/-- The two incidences descriptions have the same actual face coordinate. -/
public theorem planarMeshEdgeOccurrenceEquivIncidentFace_apply_face
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    (p : PlanarMeshEdgeOccurrence K {a,b}) :
    (planarMeshEdgeOccurrenceEquivIncidentFace K hab p).val = p.val.1 := rfl

/-- An ordered edge occurrence is uniquely represented by the actual third
vertex of its triangular face. -/
public noncomputable def planarMeshEdgeOccurrenceEquivThirdVertex
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b) :
    PlanarMeshEdgeOccurrence K {a,b} ≃
      {c : Plane // c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces} := by
  let T := {c : Plane // c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces}
  let E := {s : PlanarMeshFace K // ({a,b} : Finset Plane) ⊆ s.val}
  let F (c : T) : E := ⟨⟨{a,b,c.val}, c.property.2.2, by
    apply Finset.card_eq_three.mpr
    exact ⟨a,b,c.val,hab,c.property.1.symm,c.property.2.1.symm,rfl⟩⟩,
    by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, and_self]⟩
  refine (planarMeshEdgeOccurrenceEquivIncidentFace K hab).trans (Equiv.ofBijective F ⟨?_,?_⟩).symm
  · intro c d hcd
    have hSet : ({a,b,c.val} : Finset Plane) = {a,b,d.val} :=
      congrArg (fun s : E ↦ s.val.val) hcd
    have hc : c.val ∈ ({a,b,d.val} : Finset Plane) := by rw [← hSet]; simp
    apply Subtype.ext
    simpa only [Finset.mem_insert,Finset.mem_singleton,c.property.1,c.property.2.1,false_or] using hc
  · intro s
    let e : Finset Plane := {a,b}
    have hCard : (s.val.val \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset s.property, s.val.property.2, show e.card = 2 from Finset.card_pair hab]
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hCard
    have hcMem : c ∈ s.val.val \ e := by rw [hc]; exact Finset.mem_singleton_self _
    have hcOut : c ≠ a ∧ c ≠ b := by simpa [e] using (Finset.mem_sdiff.mp hcMem).2
    have hEq := (Finset.union_sdiff_of_subset s.property).symm
    rw [hc] at hEq
    have hVert : s.val.val = {a,b,c} := by
      simpa only [e,Finset.insert_union,Finset.singleton_union] using hEq
    refine ⟨⟨c,hcOut.1,hcOut.2,hVert ▸ s.val.property.1⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hVert.symm)


/-- The endpoints of a local side are a genuine two-vertex mesh face. -/
public theorem planarMeshSideEndpoints_mem_faces_card_two
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] (p : PlanarMeshFace K × Fin 3) :
    planarMeshSideEndpoints K p ∈ K.faces ∧ (planarMeshSideEndpoints K p).card = 2 := by
  have hNonempty : (planarMeshSideEndpoints K p).Nonempty := by
    simp only [planarMeshSideEndpoints, Finset.insert_nonempty]
  have hIndex : ∀ i : Fin 3, i ≠ finRotate 3 i := by decide
  have hVertices : (planarMeshPositiveVertices K p.1 p.2).val ≠
      (planarMeshPositiveVertices K p.1 (finRotate 3 p.2)).val := by
    intro h
    exact hIndex _ ((planarMeshPositiveVertices K p.1).injective (Subtype.ext h))
  exact ⟨K.down_closed p.1.property.1 (edge_endpoints_subset K p.1 p.2) hNonempty,
    Finset.card_pair hVertices⟩

/-- A frontier edge has a unique native face-side occurrence. -/
public theorem existsUnique_planarMeshEdgeOccurrence_at_frontier
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hFront : lineMap a b t ∈ frontier K.space) :
    ∃! _p : PlanarMeshEdgeOccurrence K {a,b}, True := by
  obtain ⟨c,hc,hUn⟩ := existsUnique_mesh_triangle_at_frontier_edge K hab hPure hEdge ht hFront
  let e := planarMeshEdgeOccurrenceEquivThirdVertex K hab
  refine ⟨e.symm ⟨c,hc⟩, trivial, fun p _ ↦ e.injective ?_⟩
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (hUn (e p).val (e p).property)

/-- The two native occurrences of an internal edge are indexed by their
actual geometric side. The `true` label means that the third vertex lies
to the left of the directed edge `a → b`. -/
public theorem exists_planarMeshEdgeOccurrence_equiv_bool_of_interior
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] [Finite K.faces]
    {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hInt : lineMap a b t ∈ interior K.space) :
    ∃ e : PlanarMeshEdgeOccurrence K {a,b} ≃ Bool, ∀ p,
      e p = true ↔
        0 < planarEdgeCross (b-a) ((planarMeshEdgeOccurrenceEquivThirdVertex K hab p).val-a) := by
  classical
  let C (z : Plane) := planarEdgeCross (b-a) (z-a)
  let T := {c : Plane // c ≠ a ∧ c ≠ b ∧ ({a,b,c} : Finset Plane) ∈ K.faces}
  obtain ⟨⟨c,⟨hca,hcb,hc,hcp⟩,hUnC⟩,⟨d,⟨hda,hdb,hd,hdn⟩,hUnD⟩⟩ :=
    exists_mesh_triangles_on_both_sides_of_interior_edge K hab hPure hEdge ht hInt
  let F (z : T) : Bool := decide (0 < C z.val)
  have hNeg (z : T) (hz : ¬ 0 < C z.val) : C z.val < 0 :=
    lt_of_le_of_ne (le_of_not_gt hz) (planarMeshCross_ne_zero_of_triangle_face K hab
      z.property.1 z.property.2.1 z.property.2.2)
  have hBij : Bijective F := by
    constructor
    · intro p q hpq
      apply Subtype.ext
      by_cases hPos : 0 < C p.val
      · have hp : F p = true := decide_eq_true hPos
        have hPosQ : 0 < C q.val := of_decide_eq_true (show F q = true from hpq.symm.trans hp)
        exact (hUnC p.val ⟨p.property.1,p.property.2.1,p.property.2.2,hPos⟩).trans
          (hUnC q.val ⟨q.property.1,q.property.2.1,q.property.2.2,hPosQ⟩).symm
      · have hp : F p = false := decide_eq_false hPos
        have hNegQ : ¬0 < C q.val := of_decide_eq_false (show F q = false from hpq.symm.trans hp)
        exact (hUnD p.val ⟨p.property.1,p.property.2.1,p.property.2.2,hNeg p hPos⟩).trans
          (hUnD q.val ⟨q.property.1,q.property.2.1,q.property.2.2,hNeg q hNegQ⟩).symm
    · intro k
      cases k
      · exact ⟨⟨d,hda,hdb,hd⟩, decide_eq_false (not_lt_of_ge hdn.le)⟩
      · exact ⟨⟨c,hca,hcb,hc⟩, decide_eq_true hcp⟩
  refine ⟨(planarMeshEdgeOccurrenceEquivThirdVertex K hab).trans (Equiv.ofBijective F hBij), fun p ↦ ?_⟩
  change decide (0 < C (planarMeshEdgeOccurrenceEquivThirdVertex K hab p).val) = true ↔ _
  exact decide_eq_true_iff

/-- Every relative-interior edge point lies either on the frontier with one
actual occurrence, or in the mesh interior with two actual occurrences. -/
public theorem planarMeshEdgeOccurrence_card_dichotomy
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] [Finite K.faces]
    {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (lineMap a b t ∈ frontier K.space ∧ Nat.card (PlanarMeshEdgeOccurrence K {a,b}) = 1) ∨
      (lineMap a b t ∈ interior K.space ∧ Nat.card (PlanarMeshEdgeOccurrence K {a,b}) = 2) := by
  by_cases hInt : lineMap a b t ∈ interior K.space
  · obtain ⟨e,_⟩ := exists_planarMeshEdgeOccurrence_equiv_bool_of_interior K hab hPure hEdge ht hInt
    exact Or.inr ⟨hInt, (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])⟩
  · have hm : lineMap a b t ∈ K.space := K.convexHull_subset_space hEdge (by
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
      exact lineMap_mem_segment ℝ a b ⟨ht.1.le, ht.2.le⟩)
    have hFront := (mem_frontier_iff_notMem_interior hm).mpr hInt
    obtain ⟨p,_,hp⟩ := existsUnique_planarMeshEdgeOccurrence_at_frontier K hab hPure hEdge ht hFront
    exact Or.inl ⟨hFront, Nat.card_eq_one_iff_unique.mpr ⟨⟨fun q z ↦
      (hp q trivial).trans (hp z trivial).symm⟩, ⟨p⟩⟩⟩

/-- One actual side occurrence identifies an entire closed frontier edge,
including the two endpoints. -/
public theorem segment_subset_frontier_of_planarMeshEdgeOccurrence_card_one
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] [Finite K.faces]
    {a b : Plane} (hab : a ≠ b)
    (hPure : ∀ s ∈ K.faces, ∃ u ∈ K.faces, s ⊆ u ∧ u.card = 3)
    (hEdge : ({a,b} : Finset Plane) ∈ K.faces)
    (hCard : Nat.card (PlanarMeshEdgeOccurrence K {a,b}) = 1) :
    segment ℝ a b ⊆ frontier K.space := by
  apply (segment_subset_closure_openSegment (𝕜 := ℝ) (x := a) (y := b)).trans
  refine closure_minimal ?_ isClosed_frontier
  intro z hz
  obtain ⟨t, ht, rfl⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hz
  rcases planarMeshEdgeOccurrence_card_dichotomy K hab hPure hEdge ht with h | h
  · exact h.1
  · omega


/-- The actual affine path along a native face side, using its chosen
positive orientation. -/
@[expose] public noncomputable def planarMeshSidePath (K : SimplicialComplex ℝ Plane)
    (p : PlanarMeshFace K × Fin 3) (t : ℝ) : Plane :=
  planarMeshTriangle (fun k ↦ (planarMeshPositiveVertices K p.1 k).val) (coordinateTriangleEdge p.2 t)

/-- Distinct native occurrences in a single edge fiber have exactly reversed
parameters, with no auxiliary endpoint or parity hypothesis. -/
public theorem planarMeshEdgeOccurrence_sidePath_reverse
    (K : SimplicialComplex ℝ Plane) [DecidableEq Plane] {a b : Plane} (hab : a ≠ b)
    {p q : PlanarMeshEdgeOccurrence K {a,b}} (hpq : p ≠ q) (t : ℝ) :
    planarMeshSidePath K p.val t = planarMeshSidePath K q.val (1-t) := by
  have hFace : p.val.1.val ≠ q.val.1.val := by
    intro h
    apply hpq
    apply (planarMeshEdgeOccurrenceEquivIncidentFace K hab).injective
    apply Subtype.ext
    rw [planarMeshEdgeOccurrenceEquivIncidentFace_apply_face,
      planarMeshEdgeOccurrenceEquivIncidentFace_apply_face]
    exact Subtype.ext h
  exact planarMeshTriangle_reverse_on_shared_edge K p.val.1.property.1 q.val.1.property.1
    hFace (planarMeshPositiveVertices K p.val.1) (planarMeshPositiveVertices K q.val.1)
    (planarMeshPositiveVertices_cross_pos K p.val.1) (planarMeshPositiveVertices_cross_pos K q.val.1)
    p.val.2 q.val.2 (p.property.trans q.property.symm) t

end LeanGeometry.Ilmanen1995
