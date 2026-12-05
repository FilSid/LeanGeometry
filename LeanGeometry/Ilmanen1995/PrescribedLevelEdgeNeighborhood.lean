module

public import LeanGeometry.Ilmanen1995.CoordinateEdgeNeighborhood

/-! # The two sides of a prescribed regular level in a circle arrangement -/

namespace LeanGeometry.Ilmanen1995

open Set
open scoped ContDiff Topology

local notation "Plane" => ℝ × ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- At a regular point of the prescribed level that is outside all the chart
circles, the mixed graph has two connected local sides. Their labels come
from the original material scalar, independently of the choice of chart. -/
public theorem exists_two_sided_neighborhood_of_prescribed_regular_level
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hSphere : ∀ i, Metric.sphere (c i) (r i) ⊆ (d i).target)
    (e : OpenPartialHomeomorph M Plane) {U : Set M} (hU : IsOpen U)
    (f : M → ℝ) (hf : ContDiffOn ℝ 1 (f ∘ e.symm) e.target)
    {a : ℝ} {x : M} (hx : x ∈ U ∩ e.source) (hxa : f x = a)
    (hreg : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0)
    (hAvoid : ∀ i, x ∉ coordinateCircleCarrier (d i) (c i) (r i)) :
    let G := {x | f x = a} ∪ ⋃ i, coordinateCircleCarrier (d i) (c i) (r i)
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∩ e.source ∧
      let A := W ∩ {y | f y < a}
      let B := W ∩ {y | a < f y}
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      W ∩ (U \ G) = A ∪ B ∧ W \ (U \ G) ⊆ closure A ∩ closure B := by
  intro G
  let C := ⋃ i, coordinateCircleCarrier (d i) (c i) (r i)
  let L := {x | f x = a}
  let V := U \ C
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite (fun i ↦ isClosed_coordinateCircleCarrier (d i) (c i) (r i) (hSphere i))
  have hV := hU.sdiff hC
  have hxV : x ∈ V ∩ e.source := ⟨⟨hx.1,fun h ↦ let ⟨i,hi⟩ := mem_iUnion.mp h; hAvoid i hi⟩,hx.2⟩
  have hEval (y : M) (hy : y ∈ e.source) : (f ∘ e.symm) (e y) = f y :=
    congrArg f (e.left_inv hy)
  obtain ⟨W,hWo,hxW,hWs,hAo,hBo,hAc,hBc,hWall,hClosure⟩ :=
    exists_two_sided_neighborhood_of_local_regular_graph (U := V) (G := L)
      e hV hf hxV ((hEval x hx.2).trans hxa) hreg
      (fun y hy ↦ by change f y = a ↔ _; rw [hEval y hy.2])
  have hA : W ∩ {y | (f ∘ e.symm) (e y) < a} = W ∩ {y | f y < a} := by
    ext y
    exact ⟨fun hy ↦ ⟨hy.1,by simpa only [mem_ofPred_eq,hEval y (hWs hy.1).2] using hy.2⟩,
      fun hy ↦ ⟨hy.1,by simpa only [mem_ofPred_eq,hEval y (hWs hy.1).2] using hy.2⟩⟩
  have hB : W ∩ {y | a < (f ∘ e.symm) (e y)} = W ∩ {y | a < f y} := by
    ext y
    exact ⟨fun hy ↦ ⟨hy.1,by simpa only [mem_ofPred_eq,hEval y (hWs hy.1).2] using hy.2⟩,
      fun hy ↦ ⟨hy.1,by simpa only [mem_ofPred_eq,hEval y (hWs hy.1).2] using hy.2⟩⟩
  have hComplement : V \ L = U \ G := by
    change (U \ C) \ L = U \ (L ∪ C)
    rw [sdiff_sdiff, union_comm C L]
  simp only [hA,hB] at hAo hBo hAc hBc hWall hClosure
  rw [hComplement] at hWall hClosure
  exact ⟨W,hWo,hxW,fun _ hy ↦ ⟨(hWs hy).1.1,(hWs hy).2⟩,
    hAo,hBo,hAc,hBc,hWall,hClosure⟩

/-- The incidences of a face along a prescribed regular-level edge propagate
to its two endpoints. The ambient graph contains both the whole level and
all chart circles, but the open edge itself meets only the prescribed level. -/
public theorem prescribed_regular_level_edge_face_incidence
    {ι : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hSphere : ∀ i, Metric.sphere (c i) (r i) ⊆ (d i).target)
    {U : Set M} (hU : IsOpen U) (f : M → ℝ) {a : ℝ}
    {γ : ℝ → M} (hγ : Continuous γ) {l u : ℝ} (hlu : l < u)
    (hEdge : ∀ y ∈ γ '' Ioo l u, y ∈ U ∧ f y = a ∧
      ∀ i, y ∉ coordinateCircleCarrier (d i) (c i) (r i))
    (hReg : ∀ y ∈ γ '' Ioo l u, ∃ e : OpenPartialHomeomorph M Plane,
      y ∈ e.source ∧ ContDiffOn ℝ 1 (f ∘ e.symm) e.target ∧
        fderiv ℝ (f ∘ e.symm) (e y) ≠ 0) (x : M) :
    let G := {x | f x = a} ∪ ⋃ i, coordinateCircleCarrier (d i) (c i) (r i)
    let C := connectedComponentIn (U \ G) x
    let side (s : Bool) : Set M := if s then {y | a < f y} else {y | f y < a}
    (∀ s, ((γ '' Ioo l u) ∩ closure (C ∩ side s)).Nonempty →
      γ '' Icc l u ⊆ closure (C ∩ side s)) ∧
    ∀ y ∈ γ '' Ioo l u, y ∈ frontier C ↔ ∃ s, y ∈ closure (C ∩ side s) := by
  intro G C side
  have hIn (y : M) (hy : y ∈ γ '' Ioo l u) : y ∉ U \ G :=
    fun hy' ↦ hy'.2 (Or.inl (hEdge y hy).2.1)
  have hLocal (y : M) (hy : y ∈ γ '' Ioo l u) :
      ∃ W, IsOpen W ∧ y ∈ W ∧ IsConnected (W ∩ side false) ∧ IsConnected (W ∩ side true) ∧
        W ∩ (U \ G) = (W ∩ side false) ∪ (W ∩ side true) ∧
          W \ (U \ G) ⊆ closure (W ∩ side false) ∩ closure (W ∩ side true) := by
    obtain ⟨e,he,hf,hr⟩ := hReg y hy
    obtain ⟨hUy,hyL,hyC⟩ := hEdge y hy
    obtain ⟨W,hWo,hyW,_,_,_,hAc,hBc,hSplit,hWall⟩ :=
      exists_two_sided_neighborhood_of_prescribed_regular_level d c r hSphere
        e hU f hf ⟨hUy,he⟩ hyL hr hyC
    exact ⟨W,hWo,hyW,hAc,hBc,hSplit,hWall⟩
  constructor
  · intro s hMeet
    rw [← closure_open_edge_image_eq_closed_edge hγ hlu]
    refine closure_subset_side_closure_of_edge
      ((isConnected_Ioo hlu).image γ hγ.continuousOn) hIn ?_ hMeet
    intro y hy
    obtain ⟨W,hWo,hyW,hAc,hBc,hSplit,hWall⟩ := hLocal y hy
    refine ⟨W,hWo,hyW,?_⟩
    cases s
    · exact ⟨fun z hz ↦ (show z ∈ W ∩ (U \ G) from hSplit.symm ▸ Or.inl hz).2,
        hAc.isPreconnected, fun z hz ↦ (hWall hz).1⟩
    · exact ⟨fun z hz ↦ (show z ∈ W ∩ (U \ G) from hSplit.symm ▸ Or.inr hz).2,
        hBc.isPreconnected, fun z hz ↦ (hWall hz).2⟩
  · intro y hy
    constructor
    · intro hyF
      obtain ⟨W,hWo,hyW,_,_,hSplit,_⟩ := hLocal y hy
      rcases mem_side_closure_of_mem_face_closure hWo hyW hSplit hyF.1 with hA | hB
      · exact ⟨false,hA⟩
      · exact ⟨true,hB⟩
    · rintro ⟨s,hyC⟩
      exact ⟨closure_mono inter_subset_left hyC,
        fun hyI ↦ hIn y hy (connectedComponentIn_subset _ _ (interior_subset hyI))⟩

/-- On a subdivision of the mixed graph, a face frontier is the union
of the closed edges with actual side incidence and the remaining frontier
vertices. The level-side labels use the defining scalar and the circle-side
labels use the defining chart radii. -/
public theorem frontier_face_eq_incident_mixed_regular_edges [LocallyConnectedSpace M]
    {ι α β : Type*} [Finite ι] (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hSphere : ∀ i, Metric.sphere (c i) (r i) ⊆ (d i).target)
    {U V : Set M} (hU : IsOpen U) (f : M → ℝ) (hf : Continuous f) {a : ℝ}
    (owner : α → ι) (γ : α ⊕ β → ℝ → M) (hγ : ∀ j, Continuous (γ j))
    (l u : α ⊕ β → ℝ) (hlu : ∀ j, l j < u j)
    (hCover : U ∩ ({y | f y = a} ∪ ⋃ i, coordinateCircleCarrier (d i) (c i) (r i)) ⊆
      (⋃ j, γ j '' Ioo (l j) (u j)) ∪ V)
    (hCircle : ∀ (j : α) y, y ∈ γ (.inl j) '' Ioo (l (.inl j)) (u (.inl j)) →
      (y ∈ U ∧ f y ≠ a) ∧ y ∈ coordinateCircleCarrier (d (owner j)) (c (owner j)) (r (owner j)) ∧
      ∀ i, i ≠ owner j → y ∉ coordinateCircleCarrier (d i) (c i) (r i))
    (hLevel : ∀ (j : β) y, y ∈ γ (.inr j) '' Ioo (l (.inr j)) (u (.inr j)) →
      y ∈ U ∧ f y = a ∧ ∀ i, y ∉ coordinateCircleCarrier (d i) (c i) (r i))
    (hReg : ∀ (j : β) y, y ∈ γ (.inr j) '' Ioo (l (.inr j)) (u (.inr j)) →
      ∃ e : OpenPartialHomeomorph M Plane, y ∈ e.source ∧
        ContDiffOn ℝ 1 (f ∘ e.symm) e.target ∧ fderiv ℝ (f ∘ e.symm) (e y) ≠ 0)
    (x : M) :
    let G := {y | f y = a} ∪ ⋃ i, coordinateCircleCarrier (d i) (c i) (r i)
    let C := connectedComponentIn (U \ G) x
    let side (j : α ⊕ β) (k : Bool) : Set M :=
      j.elim (fun i ↦ coordinateCircleSide (d (owner i)) (c (owner i)) (r (owner i)) k)
        (fun _ ↦ if k then {y | a < f y} else {y | f y < a})
    let incident (p : (α ⊕ β) × Bool) :=
      ((γ p.1 '' Ioo (l p.1) (u p.1)) ∩ closure (C ∩ side p.1 p.2)).Nonempty
    frontier C ∩ U =
      ((⋃ p : {p // incident p}, γ p.val.1 '' Icc (l p.val.1) (u p.val.1)) ∪ (V ∩ frontier C)) ∩ U := by
  intro G C side incident
  have hLc : IsClosed {y | f y = a} := isClosed_eq hf continuous_const
  have hGc : IsClosed G := hLc.union (isClosed_iUnion_of_finite
    (fun i ↦ isClosed_coordinateCircleCarrier (d i) (c i) (r i) (hSphere i)))
  have hInc (j : α ⊕ β) :
      (∀ k, incident (j,k) → γ j '' Icc (l j) (u j) ⊆ closure (C ∩ side j k)) ∧
      ∀ y ∈ γ j '' Ioo (l j) (u j), y ∈ frontier C ↔ ∃ k, y ∈ closure (C ∩ side j k) := by
    cases j with
    | inl i =>
        exact coordinate_circle_edge_face_incidence d c r hr hSphere hU hLc (owner i)
          (hγ (.inl i)) (hlu (.inl i)) (hCircle i) x
    | inr i =>
        exact prescribed_regular_level_edge_face_incidence d c r hSphere hU f
          (hγ (.inr i)) (hlu (.inr i)) (hLevel i) (hReg i) x
  have hEdgeG (j : α ⊕ β) : γ j '' Icc (l j) (u j) ⊆ G := by
    rw [← closure_open_edge_image_eq_closed_edge (hγ j) (hlu j)]
    apply closure_minimal _ hGc
    cases j with
    | inl i =>
        exact fun y hy ↦ Or.inr (mem_iUnion.mpr ⟨owner i,(hCircle i y hy).2.1⟩)
    | inr i => exact fun y hy ↦ Or.inl (hLevel i y hy).2.1
  have hF := frontier_connectedComponentIn_sdiff_inter_subset hU hGc x
  refine subset_antisymm ?_ ?_
  · intro y hy
    refine ⟨?_,hy.2⟩
    rcases hCover ⟨hy.2,hF hy⟩ with hyE | hyV
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hyE
      obtain ⟨k,hk⟩ := ((hInc j).2 y hj).mp hy.1
      exact Or.inl (mem_iUnion.mpr ⟨⟨(j,k),y,hj,hk⟩,image_mono Ioo_subset_Icc_self hj⟩)
    · exact Or.inr ⟨hyV,hy.1⟩
  · rintro y ⟨hy,hyU⟩
    refine ⟨?_,hyU⟩
    rcases hy with hyE | hyV
    · obtain ⟨⟨⟨j,k⟩,hp⟩,hj⟩ := mem_iUnion.mp hyE
      have hyC := closure_mono inter_subset_left ((hInc j).1 k hp hj)
      exact ⟨hyC,fun h ↦ (connectedComponentIn_subset _ _ (interior_subset h)).2 (hEdgeG j hj)⟩
    · exact hyV.2

end LeanGeometry.Ilmanen1995
