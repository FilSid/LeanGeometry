module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.DenselyOrdered

/-! # Propagation of face frontiers along graph edges -/

namespace LeanGeometry.Ilmanen1995

open Filter Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- The part of the closure of a component that lies in the original set
is already in the component. This is relative closedness, even when the
component is open in the ambient space. -/
public theorem closure_connectedComponentIn_inter_subset {S : Set M} {x : M} :
    closure (connectedComponentIn S x) ∩ S ⊆ connectedComponentIn S x := by
  by_cases hx : x ∈ S
  · rw [connectedComponentIn_eq_image hx]
    intro y hy
    have hC : (⟨y, hy.2⟩ : S) ∈
        closure (connectedComponent (⟨x, hx⟩ : S)) := by
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hy.1
    exact ⟨⟨y, hy.2⟩, isClosed_connectedComponent.closure_subset hC, rfl⟩
  · simp [connectedComponentIn_eq_empty hx]

/-- Every frontier point of an open complementary face that stays inside
the original open region lies on the removed graph. -/
public theorem frontier_connectedComponentIn_sdiff_inter_subset [LocallyConnectedSpace M]
    {U G : Set M} (hU : IsOpen U) (hG : IsClosed G) (x : M) :
    frontier (connectedComponentIn (U \ G) x) ∩ U ⊆ G := by
  have hC : IsOpen (connectedComponentIn (U \ G) x) := (hU.sdiff hG).connectedComponentIn
  intro y hy
  by_contra hn
  have hc := closure_connectedComponentIn_inter_subset
    (S := U \ G) (x := x) (show y ∈ closure (connectedComponentIn (U \ G) x) ∩ (U \ G)
      from ⟨hy.1.1, hy.2, hn⟩)
  exact hy.1.2 (hC.interior_eq.symm ▸ hc)

/-- In a neighborhood split by a wall into two connected open sides, a
frontier point of a complementary face forces the whole wall in that
neighborhood into the frontier. The neighborhood is allowed to be smaller
than the planar coordinate box used to obtain the two sides. -/
public theorem wall_subset_frontier_of_frontier_point
    {S W A B : Set M} (hW : IsOpen W) (hSplit : W ∩ S = A ∪ B)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hWall : W \ S ⊆ closure A ∩ closure B)
    {x y : M} (hyW : y ∈ W) (hy : y ∈ frontier (connectedComponentIn S x)) :
    W \ S ⊆ frontier (connectedComponentIn S x) := by
  let C := connectedComponentIn S x
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  obtain ⟨z, hzW, hzC⟩ := mem_closure_iff.mp hy.1 W hW hyW
  have hz : z ∈ A ∪ B := hSplit ▸ ⟨hzW, hCS hzC⟩
  have hCl : W \ S ⊆ closure C := by
    intro w hw
    rcases hz with hzA | hzB
    · have hAS : A ⊆ S := fun a ha ↦ (hSplit.symm ▸ Or.inl ha : a ∈ W ∩ S).2
      have hAC : A ⊆ C := by
        change A ⊆ connectedComponentIn S x
        rw [connectedComponentIn_eq hzC]
        exact hA.subset_connectedComponentIn hzA hAS
      exact closure_mono hAC (hWall hw).1
    · have hBS : B ⊆ S := fun b hb ↦ (hSplit.symm ▸ Or.inr hb : b ∈ W ∩ S).2
      have hBC : B ⊆ C := by
        change B ⊆ connectedComponentIn S x
        rw [connectedComponentIn_eq hzC]
        exact hB.subset_connectedComponentIn hzB hBS
      exact closure_mono hBC (hWall hw).2
  exact fun w hw ↦ ⟨hCl hw, fun h ↦ hw.2 (hCS (interior_subset h))⟩

/-- On a connected open edge of the graph, two locally connected sides
make incidence with any complementary face a global property of the
edge. Its whole closure is in the frontier if one interior point is. -/
public theorem closure_subset_frontier_of_two_sided_edge
    {I S : Set M} (hI : IsConnected I) (hIS : I ⊆ Sᶜ)
    (hLocal : ∀ y ∈ I, ∃ (W A B : Set M), IsOpen W ∧ y ∈ W ∧ W ∩ S = A ∪ B ∧
      IsPreconnected A ∧ IsPreconnected B ∧ W \ S ⊆ closure A ∩ closure B)
    {x : M} (hMeet : (I ∩ frontier (connectedComponentIn S x)).Nonempty) :
    closure I ⊆ frontier (connectedComponentIn S x) := by
  let : ConnectedSpace I := isConnected_iff_connectedSpace.mp hI
  let F := frontier (connectedComponentIn S x)
  let D : Set I := Subtype.val ⁻¹' F
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨W, A, B, hW, hyW, hSplit, hA, hB, hWall⟩ := hLocal y.val y.property
    have hw := wall_subset_frontier_of_frontier_point hW hSplit hA hB hWall hyW hy
    refine Filter.mem_of_superset
      ((hW.preimage continuous_subtype_val).mem_nhds (show y.val ∈ W from hyW))
      (fun z hz ↦ hw ⟨hz, hIS z.property⟩)
  have hDc : IsClosed D := isClosed_frontier.preimage continuous_subtype_val
  have hne : D.Nonempty := by
    obtain ⟨y,hyI,hyF⟩ := hMeet
    exact ⟨⟨y,hyI⟩,hyF⟩
  have hEq : D = univ := IsClopen.eq_univ ⟨hDc, hDo⟩ hne
  exact closure_minimal (fun y hy ↦ show (⟨y,hy⟩ : I) ∈ D by rw [hEq]; trivial) isClosed_frontier

/-- An actual closed edge parametrized on a compact interval is the closure
of its once-traversed open interior. Compactness is used for the reverse
inclusion, and continuity includes both endpoints. -/
public theorem closure_open_edge_image_eq_closed_edge {M : Type*}
    [TopologicalSpace M] [T2Space M] {γ : ℝ → M} (hγ : Continuous γ) {a b : ℝ} (hab : a < b) :
    closure (γ '' Ioo a b) = γ '' Icc a b := by
  refine subset_antisymm
    (closure_minimal (image_mono Ioo_subset_Icc_self)
      ((isCompact_Icc.image hγ).isClosed)) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact mem_closure_image (hγ.continuousAt (x := t)) ((closure_Ioo hab.ne).symm ▸ ht)

/-- The frontier of a graph face inside the ambient open region has no
isolated partial edges. It consists of the closed incident edges and the
vertices on the frontier, restricted to that region. -/
public theorem frontier_face_eq_incident_closed_edges [LocallyConnectedSpace M]
    {ι : Type*} {U G V : Set M} (hU : IsOpen U) (hG : IsClosed G)
    (I E : ι → Set M) (hGraph : U ∩ G ⊆ (⋃ i, I i) ∪ V)
    (hI : ∀ i, IsConnected (I i)) (hIG : ∀ i, I i ⊆ U ∩ G)
    (hE : ∀ i, closure (I i) = E i)
    (hLocal : ∀ i, ∀ y ∈ I i, ∃ (W A B : Set M), IsOpen W ∧ y ∈ W ∧
      W ∩ (U \ G) = A ∪ B ∧ IsPreconnected A ∧ IsPreconnected B ∧
      W \ (U \ G) ⊆ closure A ∩ closure B)
    (x : M) :
    let F := frontier (connectedComponentIn (U \ G) x)
    F ∩ U = ((⋃ i : {i // (I i ∩ F).Nonempty}, E i) ∪ (V ∩ F)) ∩ U := by
  intro F
  have hF : F ∩ U ⊆ G := frontier_connectedComponentIn_sdiff_inter_subset hU hG x
  refine subset_antisymm ?_ ?_
  · intro y hy
    refine ⟨?_, hy.2⟩
    rcases hGraph ⟨hy.2, hF hy⟩ with hi | hv
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hi
      exact Or.inl (mem_iUnion.mpr ⟨⟨i, y, hi, hy.1⟩, hE i ▸ subset_closure hi⟩)
    · exact Or.inr ⟨hv, hy.1⟩
  · rintro y ⟨hy, hyU⟩
    refine ⟨?_, hyU⟩
    rcases hy with hi | hv
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hi
      have hc := closure_subset_frontier_of_two_sided_edge (S := U \ G) (hI i.val)
        (fun _ hz hS ↦ hS.2 (hIG i.val hz).2) (hLocal i.val) i.property
      exact hc ((hE i.val).symm ▸ hi)
    · exact hv.2

/-- A chosen local side of an open edge has constant face incidence along the
edge. Incidence is the closure of the part of the face on that side. The
same face can approach from both sides, keeping the two incidences distinct. -/
public theorem closure_subset_side_closure_of_edge
    {I S Q : Set M} (hI : IsConnected I) (hIS : I ⊆ Sᶜ)
    (hLocal : ∀ y ∈ I, ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ W ∩ Q ⊆ S ∧
      IsPreconnected (W ∩ Q) ∧ W \ S ⊆ closure (W ∩ Q))
    {x : M} (hMeet : (I ∩ closure (connectedComponentIn S x ∩ Q)).Nonempty) :
    closure I ⊆ closure (connectedComponentIn S x ∩ Q) := by
  let : ConnectedSpace I := isConnected_iff_connectedSpace.mp hI
  let C := connectedComponentIn S x
  let D : Set I := Subtype.val ⁻¹' closure (C ∩ Q)
  have hDo : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨W,hWo,hyW,hQS,hWQ,hWall⟩ := hLocal y.val y.property
    obtain ⟨z,hzW,hzC,hzQ⟩ := mem_closure_iff.mp hy W hWo hyW
    have hSide : W ∩ Q ⊆ C ∩ Q := by
      have hC : W ∩ Q ⊆ C := by
        change W ∩ Q ⊆ connectedComponentIn S x
        rw [connectedComponentIn_eq hzC]
        exact hWQ.subset_connectedComponentIn ⟨hzW,hzQ⟩ hQS
      exact fun w hw ↦ ⟨hC hw, hw.2⟩
    refine Filter.mem_of_superset
      ((hWo.preimage continuous_subtype_val).mem_nhds (show y.val ∈ W from hyW)) ?_
    exact fun w hw ↦ closure_mono hSide (hWall ⟨hw,hIS w.property⟩)
  have hDc : IsClosed D := isClosed_closure.preimage continuous_subtype_val
  have hne : D.Nonempty := by
    obtain ⟨y,hyI,hyC⟩ := hMeet
    exact ⟨⟨y,hyI⟩,hyC⟩
  have hEq : D = univ := IsClopen.eq_univ ⟨hDc,hDo⟩ hne
  exact closure_minimal (fun y hy ↦ show (⟨y,hy⟩ : I) ∈ D by rw [hEq]; trivial) isClosed_closure

/-- Within a neighborhood split by two labelled sides, meeting a wall in
the closure of a face means meeting it in the closure of that face on at
least one of the sides. The labels may extend beyond the neighborhood. -/
public theorem mem_side_closure_of_mem_face_closure
    {M : Type*} [TopologicalSpace M] {x y : M} {W S Q₁ Q₂ : Set M}
    (hW : IsOpen W) (hyW : y ∈ W) (hSplit : W ∩ S = (W ∩ Q₁) ∪ (W ∩ Q₂))
    (hy : y ∈ closure (connectedComponentIn S x)) :
    y ∈ closure (connectedComponentIn S x ∩ Q₁) ∨
      y ∈ closure (connectedComponentIn S x ∩ Q₂) := by
  let C := connectedComponentIn S x
  have hCent : y ∈ closure (W ∩ C) := by
    refine mem_closure_iff.mpr fun V hVo hyV ↦ ?_
    obtain ⟨z,hz,hzC⟩ := mem_closure_iff.mp hy (V ∩ W) (hVo.inter hW) ⟨hyV,hyW⟩
    exact ⟨z,hz.1,hz.2,hzC⟩
  have hsub : W ∩ C ⊆ (C ∩ Q₁) ∪ (C ∩ Q₂) := by
    rintro z ⟨hzW,hzC⟩
    have hz : z ∈ (W ∩ Q₁) ∪ (W ∩ Q₂) :=
      hSplit ▸ ⟨hzW, connectedComponentIn_subset S x hzC⟩
    exact hz.imp (fun h ↦ ⟨hzC,h.2⟩) (fun h ↦ ⟨hzC,h.2⟩)
  have hy' := closure_mono hsub hCent
  rwa [closure_union] at hy'

end LeanGeometry.Ilmanen1995
