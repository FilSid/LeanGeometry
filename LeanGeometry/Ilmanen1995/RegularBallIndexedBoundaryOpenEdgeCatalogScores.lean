module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalCommonEdgeLift

/-! # Score labels of separate periodic components of the same level -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable {G : ι → Set M} (owner : ι → Option (Fin D.n))
  (hOwner : ∀ i, G i ⊆ {x | D.score (owner i) x = 0})
  (hScoreCover : ∀ l, {x | D.score l x = 0} ⊆ ⋃ i : {i // owner i = l}, G i.val)

include hOwner hScoreCover in
/-- Coverage of each level by its own periodic components yields
the full physical carrier. Different components can have the same
score index. -/
public theorem indexed_original_carriers_eq_graph : (⋃ i, G i) = D.graph := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨owner i,hOwner i hi⟩
  · intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hScoreCover l hl)
    exact mem_iUnion.mpr ⟨i.val,hi⟩

variable {γ : ι → ℝ → M} {a b : ι → ℝ} {n : ι → ℕ}
  {p : ∀ i, Fin (n i+1) → ℝ} (graph : MaterialPeriodicSubdivision γ a b G n p)

local notation "O" => Σ i : ι, Fin (n i)
local notation "α" => periodicGraphEdgePath γ p

include hOwner hScoreCover graph in
/-- Away from original subdivision vertices, the score of the carrying
component is the only active one. A second score would give a distinct
carrier meeting the very same open edge. -/
public theorem active_score_on_indexed_original_openEdge (d : O) {x : M}
    (hx : x ∈ periodicGraphOpenEdge γ p d) :
    D.score (owner d.1) x = 0 ∧ ∀ l, l ≠ owner d.1 → D.score l x ≠ 0 := by
  have hxC : x ∈ periodicGraphClosedEdge γ p d :=
    image_mono Ioo_subset_Icc_self hx
  have hxOwner : x ∈ G d.1 :=
    (graph.cover d.1).symm ▸ mem_iUnion.mpr ⟨d.2,hxC⟩
  refine ⟨hOwner d.1 hxOwner,fun l hl hs ↦ ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hScoreCover l hs)
  have hne : i.val ≠ d.1 := fun he ↦ hl (i.property.symm.trans (congrArg owner he))
  exact disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph d i.val hne) hx hi

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  {V : Set M} {m : (Σ i : ι, Fin (n i)) ⊕ F.Cut → ℕ}
  {q : ∀ i : (Σ j : ι, Fin (n j)) ⊕ F.Cut, Fin (m i+1) → ℝ}
  (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)

local notation "Γ" => Sum.elim α F.path

include hOwner hScoreCover graph data in
/-- The normalized parameter of each open refined original edge stays
in the open old edge, so it inherits exactly the same active score. -/
public theorem active_score_on_indexed_common_refined_original_edge
    (d : O) (j : Fin (m (Sum.inl d))) {x : M}
    (hx : x ∈ periodicGraphOpenEdge Γ q ⟨Sum.inl d,j⟩) :
    D.score (owner d.1) x = 0 ∧ ∀ l, l ≠ owner d.1 → D.score l x ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := hx
  have hL := data.node_mem_unitInterval (Sum.inl d) j.castSucc
  have hR := data.node_mem_unitInterval (Sum.inl d) j.succ
  have ht' : t ∈ I° := ⟨hL.1.trans_lt ht.1,ht.2.trans_le hR.2⟩
  obtain ⟨_,H,_,hH⟩ := graph.exists_edge_unitInterval_homeomorphs d
  have hxO : α d t ∈ periodicGraphOpenEdge γ p d :=
    hH ⟨t,ht'⟩ ▸ (H ⟨t,ht'⟩).property
  exact D.active_score_on_indexed_original_openEdge owner hOwner hScoreCover graph d hxO

include hOwner hScoreCover graph data in
/-- From a single physical incidence, lift the whole refined original
edge with a score indexed by its periodic component. -/
public theorem exists_indexed_common_originalEdge_germLift_of_incidence
    (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (d : O) (k : Fin (m (Sum.inl d))) (t₀ : I°)
    (hIncident : periodicGraphEdgePath Γ q ⟨Sum.inl d,k⟩ t₀.val ∈
      closure (connectedComponentIn U (F.representative f).val)) :
    let path := periodicGraphEdgePath Γ q ⟨Sum.inl d,k⟩
    ∃ L : I° → MaterialCutOpen (F.finalFace f), Continuous L ∧
      (∀ t, (L t).project.val = path t.val) ∧
      (∀ (t : I°) (z : MaterialCutOpen (F.finalFace f)),
        z.project.val = path t.val → z = L t) ∧
      ∀ t, L t ∈ MaterialCutOpen.boundary (F.finalFace f) := by
  intro path
  have hActive (t : I°) :
      D.score (owner d.1) (path t.val) = 0 ∧
        ∀ l, l ≠ owner d.1 → D.score l (path t.val) ≠ 0 :=
    D.active_score_on_indexed_common_refined_original_edge owner hOwner hScoreCover graph F data d k
      (data.interior ⟨Sum.inl d,k⟩ ▸ mem_image_of_mem _ t.property)
  obtain ⟨L,hL,hProj,hUniq,hFront⟩ := D.exists_originalEdge_germLift_of_one_incident_point
    hr hC2 F f j hChart hMin data d k (owner d.1) ⟨t₀,hIncident⟩
    (fun t ↦ (hActive t).1) (fun t ↦ (hActive t).2)
  exact ⟨L,hL,hProj,hUniq,fun t ↦ (hFront t).1⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
