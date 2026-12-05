module

public import LeanGeometry.Ilmanen1995.GenusComparison
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Connected components of finite closed gluings

The components of a space covered by finitely many nonempty connected closed
sets are the components of their intersection graph. This identifies the
component count used when gluing surface pieces along boundary circles.
-/

namespace LeanGeometry.Ilmanen1995

open Set

variable {X ι : Type*} [TopologicalSpace X]

/-- Distinct members of a closed cover are adjacent when they intersect. -/
@[expose] public def closedCoverIntersectionGraph (A : ι → Set X) : SimpleGraph ι :=
  SimpleGraph.fromRel (fun i j ↦ (A i ∩ A j).Nonempty)

/-- Finite closed connected covers identify topological components with
components of the graph linking intersecting members of the cover. -/
public noncomputable def connectedComponentsEquivOfFiniteClosedCover [Finite ι]
    (A : ι → Set X) (hClosed : ∀ i, IsClosed (A i)) (hConnected : ∀ i, IsConnected (A i))
    (hCover : (⋃ i, A i) = univ) :
    (closedCoverIntersectionGraph A).ConnectedComponent ≃ ConnectedComponents X := by
  classical
  let G := closedCoverIntersectionGraph A
  choose p hp using fun i ↦ (hConnected i).nonempty
  have hcp {i : ι} {x : X} (hx : x ∈ A i) :
      ConnectedComponents.mk (p i) = ConnectedComponents.mk x :=
    ConnectedComponents.coe_eq_coe'.mpr
      ((hConnected i).isPreconnected.subset_connectedComponent hx (hp i))
  have hadj {i j : ι} (h : G.Adj i j) : ConnectedComponents.mk (p i) = ConnectedComponents.mk (p j) := by
    have hmeet := ((SimpleGraph.fromRel_adj (fun i j ↦ (A i ∩ A j).Nonempty) i j).mp h).2
    rw [inter_comm (A j) (A i), or_self] at hmeet
    obtain ⟨x, hxi, hxj⟩ := hmeet
    exact (hcp hxi).trans (hcp hxj).symm
  have hmap (i j : ι) (h : G.Reachable i j) :
      ConnectedComponents.mk (p i) = ConnectedComponents.mk (p j) := by
    have hr := (G.reachable_iff_reflTransGen i j).mp h
    clear h
    induction hr with
    | refl => rfl
    | tail _ hj ih => exact ih.trans (hadj hj)
  let map : G.ConnectedComponent → ConnectedComponents X :=
    Quot.lift (fun i ↦ ConnectedComponents.mk (p i)) hmap
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ (fun i j heq ↦ ?_) c d
    change ConnectedComponents.mk (p i) = ConnectedComponents.mk (p j) at heq
    let U : Set X := ⋃ k : {k // G.Reachable i k}, A k
    let V : Set X := ⋃ k : {k // ¬ G.Reachable i k}, A k
    have hmem (k : ι) {x : X} (hx : x ∈ A k) : x ∈ U ↔ G.Reachable i k := by
      constructor
      · rintro h
        obtain ⟨l, hxl⟩ := mem_iUnion.mp h
        by_cases hEq : l.val = k
        · exact hEq ▸ l.property
        · have hAdj : G.Adj l.val k :=
            (SimpleGraph.fromRel_adj (fun i j ↦ (A i ∩ A j).Nonempty) l.val k).mpr
              ⟨hEq, Or.inl ⟨x, hxl, hx⟩⟩
          exact l.property.trans hAdj.reachable
      · exact fun h ↦ mem_iUnion.mpr ⟨⟨k, h⟩, hx⟩
    have huv : Uᶜ = V := by
      ext x
      constructor
      · intro hx
        have hAll : x ∈ ⋃ i, A i := hCover.symm ▸ mem_univ x
        obtain ⟨k, hk⟩ := mem_iUnion.mp hAll
        exact mem_iUnion.mpr ⟨⟨k, mt (hmem k hk).mpr hx⟩, hk⟩
      · intro hx
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        exact mt (hmem k.val hk).mp k.property
    have hclopen : IsClopen U :=
      ⟨isClosed_iUnion_of_finite (fun k ↦ hClosed k), isClosed_compl_iff.mp
        (huv.symm ▸ isClosed_iUnion_of_finite (fun k : {k // ¬ G.Reachable i k} ↦ hClosed k))⟩
    have hi : p i ∈ U := (hmem i (hp i)).mpr SimpleGraph.Reachable.rfl
    have hj : p j ∈ connectedComponent (p i) := ConnectedComponents.coe_eq_coe'.mp heq.symm
    exact SimpleGraph.ConnectedComponent.sound ((hmem j (hp j)).mp (hclopen.connectedComponent_subset hi hj))
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hx : x ∈ ⋃ i, A i := hCover.symm ▸ mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨G.connectedComponentMk i, hcp hi⟩

/-- If two closed pieces have been decomposed into their connected pieces,
and the seam indices record exactly which opposite pieces meet, the seam
incidence graph computes the topological components of the union. -/
public noncomputable def connectedComponentsEquivOfBoundaryIncidence
    {L R S : Type*} [Finite L] [Finite R] (l : S → L) (r : S → R)
    (A : L → Set X) (B : R → Set X)
    (hAClosed : ∀ i, IsClosed (A i)) (hBClosed : ∀ j, IsClosed (B j))
    (hAConnected : ∀ i, IsConnected (A i)) (hBConnected : ∀ j, IsConnected (B j))
    (hADisjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hBDisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hMeet : ∀ i j, (A i ∩ B j).Nonempty ↔ ∃ s, l s = i ∧ r s = j)
    (hCover : (⋃ i, A i) ∪ (⋃ j, B j) = univ) :
    (boundaryIncidenceGraph l r).ConnectedComponent ≃ ConnectedComponents X := by
  have hGraph : boundaryIncidenceGraph l r = closedCoverIntersectionGraph (Sum.elim A B) := by
    ext i j
    rw [boundaryIncidenceGraph, closedCoverIntersectionGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := fun hij : i ≠ j ↦ disjoint_iff_inter_eq_empty.mp (hADisjoint hij)
        simp [inter_comm (A j) (A i)]
        intro hij
        rw [h hij]
        exact not_nonempty_empty
      | inr j =>
        simpa [inter_comm (B j) (A i), eq_comm] using (hMeet i j).symm
    | inr i =>
      cases j with
      | inl j =>
        simpa [inter_comm (B i) (A j), eq_comm] using (hMeet j i).symm
      | inr j =>
        have h := fun hij : i ≠ j ↦ disjoint_iff_inter_eq_empty.mp (hBDisjoint hij)
        simp [inter_comm (B j) (B i)]
        intro hij
        rw [h hij]
        exact not_nonempty_empty
  rw [hGraph]
  refine connectedComponentsEquivOfFiniteClosedCover (Sum.elim A B)
    (fun i ↦ by cases i; exacts [hAClosed _, hBClosed _])
    (fun i ↦ by cases i; exacts [hAConnected _, hBConnected _]) ?_
  simpa only [iUnion_sum, Sum.elim_inl, Sum.elim_inr] using hCover

private def componentCarrier (U : Set X) (c : ConnectedComponents U) : Set X :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})

private theorem isClosed_componentCarrier {U : Set X} (hU : IsClosed U) (c : ConnectedComponents U) :
    IsClosed (componentCarrier U c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  apply hU.isClosedEmbedding_subtypeVal.isClosedMap
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

private theorem isConnected_componentCarrier (U : Set X) (c : ConnectedComponents U) :
    IsConnected (componentCarrier U c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentCarrier, connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

private theorem pairwise_disjoint_componentCarrier (U : Set X) :
    Pairwise (fun c d ↦ Disjoint (componentCarrier U c) (componentCarrier U d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  have h : q = p := Subtype.ext hqp
  subst q
  exact hcd (hp.symm.trans hq)

private theorem iUnion_componentCarrier (U : Set X) :
    (⋃ c, componentCarrier U c) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, p, _, rfl⟩ := mem_iUnion.mp hx
    exact p.property
  · intro hx
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk (⟨x, hx⟩ : U), ⟨⟨x, hx⟩, rfl, rfl⟩⟩

/-- For a union of two closed sets, the graph of their actual topological
components glued along the components of their intersection computes the
components of the ambient space. The seam maps are induced by inclusion. -/
public noncomputable def connectedComponentsEquivOfClosedUnion
    {U V : Set X} [Finite (ConnectedComponents U)] [Finite (ConnectedComponents V)]
    (hU : IsClosed U) (hV : IsClosed V) (hcover : U ∪ V = univ) :
    (boundaryIncidenceGraph
      (Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_left : U ∩ V ⊆ U)))
      (Continuous.connectedComponentsMap (continuous_inclusion (inter_subset_right : U ∩ V ⊆ V)))).ConnectedComponent ≃
      ConnectedComponents X := by
  refine connectedComponentsEquivOfBoundaryIncidence _ _ (componentCarrier U) (componentCarrier V)
    (isClosed_componentCarrier hU) (isClosed_componentCarrier hV)
    (isConnected_componentCarrier U) (isConnected_componentCarrier V)
    (pairwise_disjoint_componentCarrier U) (pairwise_disjoint_componentCarrier V) ?_ ?_
  · intro c d
    constructor
    · rintro ⟨x, ⟨p, hp, rfl⟩, q, hq, hqp⟩
      obtain ⟨q, hqmem⟩ := q
      dsimp at hqp
      subst q
      exact ⟨ConnectedComponents.mk (⟨p.val, p.property, hqmem⟩ : ↥(U ∩ V)), hp, hq⟩
    · rintro ⟨s, hs, hs'⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
      exact ⟨x.val, ⟨⟨x.val, x.property.1⟩, hs, rfl⟩, ⟨⟨x.val, x.property.2⟩, hs', rfl⟩⟩
  · rw [iUnion_componentCarrier, iUnion_componentCarrier, hcover]

/-- In a finite closed gluing, the number of components lost by joining
the two pieces is at most the number of components of their intersection. -/
public theorem card_components_le_card_inter_add_card_union_of_closed_cover
    {U V : Set X} [Finite (ConnectedComponents U)] [Finite (ConnectedComponents V)]
    [Finite (ConnectedComponents ↥(U ∩ V))]
    (hU : IsClosed U) (hV : IsClosed V) (hcover : U ∪ V = univ) :
    Nat.card (ConnectedComponents U) + Nat.card (ConnectedComponents V) ≤
      Nat.card (ConnectedComponents ↥(U ∩ V)) + Nat.card (ConnectedComponents X) := by
  rw [← Nat.card_congr (connectedComponentsEquivOfClosedUnion hU hV hcover)]
  exact left_right_card_le_gluing_card_add_components _ _

end LeanGeometry.Ilmanen1995
