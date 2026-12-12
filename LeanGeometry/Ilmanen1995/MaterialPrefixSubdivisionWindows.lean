module

public import LeanGeometry.Ilmanen1995.MaterialPrefixSubdivision
public import LeanGeometry.Ilmanen1995.RegularBallPrefixLocalGeometry

/-! # Exact material comparison windows for the retained graph of a slit prefix -/

namespace LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily

open Set Topology

local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M ι : Type*} [TopologicalSpace M] {U : Set M}
  (F : MaterialFaceSlitFamily U) (depth : ConnectedComponents ↥U → ℕ)

/-- Away from all inactive closed slits, the corresponding prefix face
and complete final face have exactly the same open material points. -/
public theorem compl_inactiveSlitCarrier_inter_prefixFace_eq_finalFace
    (f : ConnectedComponents ↥U) :
    (F.inactiveSlitCarrier depth)ᶜ ∩ F.prefixFace f (depth f) =
      (F.inactiveSlitCarrier depth)ᶜ ∩ F.finalFace f := by
  ext x
  constructor
  · rintro ⟨hW,hC,hAvoid⟩
    refine ⟨hW,hC,?_⟩
    intro hSlit
    obtain ⟨d,hd⟩ := mem_iUnion.mp hSlit
    by_cases h : d.val < depth f
    · exact hAvoid (mem_iUnion.mpr ⟨⟨d,h⟩,hd⟩)
    · exact hW (mem_iUnion.mpr ⟨⟨⟨f,d⟩,h⟩,hd⟩)
  · rintro ⟨hW,hC,hAvoid⟩
    refine ⟨hW,hC,?_⟩
    intro hSlit
    obtain ⟨d,hd⟩ := mem_iUnion.mp hSlit
    exact hAvoid (mem_iUnion.mpr ⟨d.val,hd⟩)

/-- Only the original endpoint positions of the inactive slits can
obstruct comparison on the retained closed graph. -/
@[expose] public noncomputable def inactiveSlitEndpoints : Set M :=
  range fun d : {c : F.Cut // ¬ c.2.val < depth c.1} × Bool ↦
    F.path d.1.val (if d.2 then 1 else 0)

private theorem inactive_openSlit_disjoint_active_closedSlit
    (c : {c : F.Cut // ¬ c.2.val < depth c.1}) (d : F.ActivePrefixCut depth) :
    Disjoint (F.path c.val '' I°) (F.path d.val '' I) := by
  rcases c with ⟨⟨f,j⟩,hj⟩
  rcases d with ⟨⟨g,k⟩,hk⟩
  by_cases h : f = g
  · subst g
    have hOlder : k < j := (show k.val < depth f from hk).trans_le (le_of_not_gt hj)
    exact F.disjoint_open_path_closed_path_of_earlier f hOlder
  · exact F.disjoint_open_path_closed_path_of_face_ne h

/-- At any point of the retained physical carrier, hitting an inactive
closed slit is exactly hitting an original endpoint of an inactive
slit. Open points of a later slit avoid every older closed slit in
its face, and distinct original faces cannot create an extra contact. -/
public theorem retainedCarrier_mem_inactiveSlitCarrier_iff_endpoint
    (α : ι → ℝ → M) (hOutside : ∀ i, Disjoint (α i '' I) U)
    {x : M} (hx : x ∈ (⋃ i, α i '' I) ∪ F.prefixSlitCarrier depth) :
    x ∈ F.inactiveSlitCarrier depth ↔ x ∈ F.inactiveSlitEndpoints depth := by
  constructor
  · intro h
    obtain ⟨d,t,ht,htx⟩ := mem_iUnion.mp h
    by_cases h0 : t = 0
    · subst t
      exact ⟨(d,false),htx⟩
    by_cases h1 : t = 1
    · subst t
      exact ⟨(d,true),htx⟩
    have ht' : t ∈ I° := ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
    have hOpen : x ∈ F.path d.val '' I° := ⟨t,ht',htx⟩
    rcases hx with hOld | hActive
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hOld
      exact (disjoint_left.mp (hOutside i) hi
        (connectedComponentIn_subset _ _ (F.open_path_subset_face _ hOpen))).elim
    · obtain ⟨c,hc⟩ := mem_iUnion.mp hActive
      exact (disjoint_left.mp (F.inactive_openSlit_disjoint_active_closedSlit depth d c) hOpen hc).elim
  · rintro ⟨⟨d,b⟩,rfl⟩
    refine mem_iUnion.mpr ⟨d,mem_image_of_mem _ ?_⟩
    cases b
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨zero_le_one,le_rfl⟩

variable (α : ι → ℝ → M) {marks : Set M} {n : ι ⊕ F.Cut → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim α F.path) marks n p)

local notation "j₀" => MaterialFaceSlitFamily.prefixArcEmbedding F (ι := ι) depth
local notation "E₀" => Σ i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth, Fin (n (j₀ i))
local notation "γ₀" => MaterialFaceSlitFamily.prefixArcs F depth α
local notation "p₀" => fun i : ι ⊕ MaterialFaceSlitFamily.ActivePrefixCut F depth ↦ p (j₀ i)
local notation "Graph₀" => ⋃ e : E₀, periodicGraphClosedEdge γ₀ p₀ e
local notation "Safe" => (F.inactiveSlitCarrier depth)ᶜ

include data in
/-- A closed retained subedge lies in the open comparison window at all
points except its actual inactive endpoint contacts. This criterion
also applies at the old parameter endpoints. -/
public theorem prefix_closedEdge_mem_comparisonWindow_iff
    (hOutside : ∀ i, Disjoint (α i '' I) U)
    (e : E₀) {x : M} (hx : x ∈ periodicGraphClosedEdge γ₀ p₀ e) :
    x ∈ Safe ↔ x ∉ F.inactiveSlitEndpoints depth := by
  have hxG : x ∈ Graph₀ := mem_iUnion.mpr ⟨e,hx⟩
  rw [F.prefix_closedGraph_eq depth α data] at hxG
  exact not_congr (F.retainedCarrier_mem_inactiveSlitCarrier_iff_endpoint depth α hOutside hxG)

include data in
/-- Every nonvertex of the retained closed graph belongs to the same
open comparison window, with no new subdivision. -/
public theorem prefix_nonvertex_mem_comparisonWindow
    {x : M} (hx : x ∈ Graph₀) (hxV : x ∉ periodicGraphVertices γ₀ p₀) :
    x ∈ Safe := by
  let retained := F.restrict_commonSubdivision_prefix depth α data
  obtain ⟨e,he,_⟩ := retained.existsUnique_openEdge_of_mem_graph_not_vertex hx hxV
  exact disjoint_left.mp (F.prefix_openEdge_disjoint_inactiveSlitCarrier depth α data e) he

include data in
/-- At every retained nonvertex, a physical open neighborhood
identifies the prefix face with its complete final face. The chosen
window is independent of which retained edge contains the point. -/
public theorem exists_prefix_comparisonWindow_at_nonvertex [Finite (ConnectedComponents ↥U)]
    (f : ConnectedComponents ↥U)
    {x : M} (hx : x ∈ Graph₀) (hxV : x ∉ periodicGraphVertices γ₀ p₀) :
    ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ W ⊆ Safe ∧
      W ∩ F.prefixFace f (depth f) = W ∩ F.finalFace f :=
  ⟨Safe,(F.isClosed_inactiveSlitCarrier depth).isOpen_compl,
    F.prefix_nonvertex_mem_comparisonWindow depth α data hx hxV,Subset.rfl,
    F.compl_inactiveSlitCarrier_inter_prefixFace_eq_finalFace depth f⟩

end LeanGeometry.Ilmanen1995.MaterialFaceSlitFamily
