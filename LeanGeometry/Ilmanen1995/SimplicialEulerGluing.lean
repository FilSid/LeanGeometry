module

public import LeanGeometry.Ilmanen1995.MaterialSimplicialRealization
public import LeanGeometry.Ilmanen1995.CapEuler
public import Mathlib.Data.Finset.Card
import LeanGeometry.Ilmanen1995.GaussBonnetAssembly

/-! # Euler counts of compatible geometric subcomplexes

Two pieces of a single geometric triangulation meet in the geometric
realization of their common faces. In the surface case the vertex, edge
and triangle counts satisfy inclusion–exclusion. -/

namespace LeanGeometry.Ilmanen1995

open Geometry Set
open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The faces with the specified number of vertices of a finite complex. -/
@[expose] public noncomputable def geometricFacesOfCard
    (K : SimplicialComplex ℝ V) [Finite K.faces] (n : ℕ) : Finset (Finset V) := by
  classical
  exact (Set.toFinite K.faces).toFinset.filter (fun s ↦ s.card = n)

-- The finite count below depends on the face set, not on a chosen enumeration.
@[simp] public theorem mem_geometricFacesOfCard
    {K : SimplicialComplex ℝ V} [Finite K.faces] {n : ℕ} {s : Finset V} :
    s ∈ geometricFacesOfCard K n ↔ s ∈ K.faces ∧ s.card = n := by
  classical
  simp [geometricFacesOfCard]

/-- The Euler count in dimensions zero through two. -/
@[expose] public noncomputable def geometricSurfaceEuler
    (K : SimplicialComplex ℝ V) [Finite K.faces] : ℤ :=
  ((geometricFacesOfCard K 1).card : ℤ) -
    (geometricFacesOfCard K 2).card + (geometricFacesOfCard K 3).card

/-- Inclusion of faces induces inclusion of the actual geometric carriers. -/
public theorem geometricSpace_subset_of_subcomplex {P Q : SimplicialComplex ℝ V}
    (hP : P ≤ Q) : P.space ⊆ Q.space := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  exact (Q.convexHull_subset_space (hP hs)) hxs

/-- If the faces of one triangulation are divided between two subcomplexes,
their carriers cover the same geometric space. -/
public theorem geometricSpace_eq_union_of_faces_eq_union
    {Q P C : SimplicialComplex ℝ V} (hQ : Q.faces = P.faces ∪ C.faces) :
    Q.space = P.space ∪ C.space := by
  ext x
  simp only [SimplicialComplex.mem_space_iff,mem_union,hQ]
  constructor
  · rintro ⟨s,hs | hs,hxs⟩
    · exact Or.inl ⟨s,hs,hxs⟩
    · exact Or.inr ⟨s,hs,hxs⟩
  · rintro (⟨s,hs,hxs⟩ | ⟨s,hs,hxs⟩)
    · exact ⟨s,Or.inl hs,hxs⟩
    · exact ⟨s,Or.inr hs,hxs⟩

/-- Two subcomplexes of the same ambient triangulation intersect exactly
in the carrier of their common faces. This uses genuine geometric
intersections of simplices and closure under their nonempty faces. -/
public theorem geometricSpace_inf_of_common_complex
    {Q P C : SimplicialComplex ℝ V} (hP : P ≤ Q) (hC : C ≤ Q) :
    (P ⊓ C).space = P.space ∩ C.space := by
  apply subset_antisymm
  · exact subset_inter (geometricSpace_subset_of_subcomplex inf_le_left)
      (geometricSpace_subset_of_subcomplex inf_le_right)
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp hx.1
    obtain ⟨t,ht,hxt⟩ := SimplicialComplex.mem_space_iff.mp hx.2
    classical
    have hst : x ∈ convexHull ℝ ((s ∩ t : Finset V) : Set V) := by
      rw [Finset.coe_inter, ← Q.convexHull_inter_convexHull (hP hs) (hC ht)]
      exact ⟨hxs,hxt⟩
    have hn : (s ∩ t).Nonempty := Finset.coe_nonempty.mp
      (convexHull_nonempty_iff.mp ⟨x,hst⟩)
    exact SimplicialComplex.mem_space_iff.mpr
      ⟨s ∩ t, ⟨P.down_closed hs Finset.inter_subset_left hn,
        C.down_closed ht Finset.inter_subset_right hn⟩,hst⟩

/-- The actual realization of a finite geometric complex is compact. -/
public theorem isCompact_geometricSpace (K : SimplicialComplex ℝ V) [Finite K.faces] :
    IsCompact K.space := by
  have hspace : K.space = ⋃ s : K.faces, convexHull ℝ (s.val : Set V) := by
    ext x
    simp only [mem_iUnion,SimplicialComplex.mem_space_iff,Subtype.exists]
    exact ⟨fun ⟨s,hs,hx⟩ ↦ ⟨s,hs,hx⟩, fun ⟨s,hs,hx⟩ ↦ ⟨s,hs,hx⟩⟩
  rw [hspace]
  exact isCompact_iUnion (fun s : K.faces ↦ s.val.finite_toSet.isCompact_convexHull ℝ)

/-- Inclusion–exclusion holds separately for vertices, edges, and triangles
of a compatible pair of geometric subcomplexes. -/
public theorem card_geometricFaces_gluing
    {Q P C : SimplicialComplex ℝ V} [Finite Q.faces] [Finite P.faces]
    [Finite C.faces] [Finite (P ⊓ C).faces] (hQ : Q.faces = P.faces ∪ C.faces) (n : ℕ) :
    (geometricFacesOfCard Q n).card + (geometricFacesOfCard (P ⊓ C) n).card =
      (geometricFacesOfCard P n).card + (geometricFacesOfCard C n).card := by
  classical
  have hUnion : geometricFacesOfCard Q n =
      geometricFacesOfCard P n ∪ geometricFacesOfCard C n := by
    ext s
    simp only [mem_geometricFacesOfCard, Finset.mem_union,hQ,mem_union]
    tauto
  have hInter : geometricFacesOfCard (P ⊓ C) n =
      geometricFacesOfCard P n ∩ geometricFacesOfCard C n := by
    ext s
    simp only [mem_geometricFacesOfCard, Finset.mem_inter]
    change (s ∈ P.faces ∧ s ∈ C.faces) ∧ s.card = n ↔ _
    tauto
  rw [hUnion,hInter]
  exact Finset.card_union_add_card_inter _ _

/-- The two-dimensional Euler counts give the inclusion–exclusion formula
for two subcomplexes of a common geometric triangulation. -/
public theorem geometricSurfaceEuler_gluing
    {Q P C : SimplicialComplex ℝ V} [Finite Q.faces] [Finite P.faces]
    [Finite C.faces] [Finite (P ⊓ C).faces] (hQ : Q.faces = P.faces ∪ C.faces) :
    geometricSurfaceEuler Q + geometricSurfaceEuler (P ⊓ C) =
      geometricSurfaceEuler P + geometricSurfaceEuler C := by
  have h₁ := card_geometricFaces_gluing hQ 1
  have h₂ := card_geometricFaces_gluing hQ 2
  have h₃ := card_geometricFaces_gluing hQ 3
  unfold geometricSurfaceEuler
  omega

/-- A seam subdivided cyclically has zero Euler count. The map `tail`
assigns each actual edge of the seam to its initial vertex. -/
public theorem geometricSurfaceEuler_eq_zero_of_cyclic_edges
    (S : SimplicialComplex ℝ V) [Finite S.faces]
    (hDim : ∀ s ∈ S.faces, s.card ≤ 2)
    (tail : geometricFacesOfCard S 2 → geometricFacesOfCard S 1)
    (hTail : ∀ v, ∃! e, tail e = v) :
    geometricSurfaceEuler S = 0 := by
  classical
  have hEmpty : geometricFacesOfCard S 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs,hSize⟩ := mem_geometricFacesOfCard.mp hs
    have h := hDim s hs
    omega
  have he := boundary_edges_card_eq_vertices tail hTail
  unfold geometricSurfaceEuler
  simp only [Fintype.card_coe] at he
  rw [hEmpty,Finset.card_empty]
  omega

end LeanGeometry.Ilmanen1995
