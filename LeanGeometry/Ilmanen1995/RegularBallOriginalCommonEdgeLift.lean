module

public import LeanGeometry.Ilmanen1995.RegularBallOriginalEdgeGermLiftIncidence
public import LeanGeometry.Ilmanen1995.MaterialCutOpenBoundary
public import LeanGeometry.Ilmanen1995.MaterialOriginalEdgeSubdivisionSides
public import LeanGeometry.Ilmanen1995.MixedPeriodicFaceWalks

/-! # Lift of a common refined original edge from a single actual incidence -/

namespace LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement

open Set Topology Function
open scoped ContDiff

local notation "Plane" => ℝ × ℝ
local notation "I" => Icc (0 : ℝ) 1
local notation "I°" => Ioo (0 : ℝ) 1

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

omit [FiniteDimensional ℝ E] in
/-- On a common refinement of the actual original periodic graph and
slits, the original edge's curve is the unique active score at every
open parameter. The old periodic endpoints already separate the
intersections of original curves. -/
public theorem active_score_on_common_refined_original_edge
    (F : MaterialFaceSlitFamily U)
    {γ : Option (Fin D.n) → ℝ → M} {a b : Option (Fin D.n) → ℝ}
    {G : Option (Fin D.n) → Set M} {n : Option (Fin D.n) → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
    (graph : MaterialPeriodicSubdivision γ a b G n p)
    (hG : ∀ i, G i = {z | D.score i z = 0})
    {V : Set M} {m : (Σ i, Fin (n i)) ⊕ F.Cut → ℕ} {q : ∀ i, Fin (m i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)
    (d : Σ i, Fin (n i)) (j : Fin (m (Sum.inl d))) {x : M}
    (hx : x ∈ periodicGraphOpenEdge (Sum.elim (periodicGraphEdgePath γ p) F.path) q ⟨Sum.inl d,j⟩) :
    D.score d.1 x = 0 ∧ ∀ l, l ≠ d.1 → D.score l x ≠ 0 := by
  obtain ⟨t,ht,rfl⟩ := hx
  have hL := data.node_mem_unitInterval (Sum.inl d) j.castSucc
  have hR := data.node_mem_unitInterval (Sum.inl d) j.succ
  have ht' : t ∈ I° := ⟨hL.1.trans_lt ht.1,ht.2.trans_le hR.2⟩
  obtain ⟨_,H,_,hH⟩ := graph.exists_edge_unitInterval_homeomorphs d
  have hxO : periodicGraphEdgePath γ p d t ∈ periodicGraphOpenEdge γ p d :=
    hH ⟨t,ht'⟩ ▸ (H ⟨t,ht'⟩).property
  have hxC : periodicGraphEdgePath γ p d t ∈ periodicGraphClosedEdge γ p d :=
    (graph.openEdge_geometry d).2.1 ▸ subset_closure hxO
  have hxOwner : periodicGraphEdgePath γ p d t ∈ G d.1 := by
    rw [graph.cover d.1]
    exact mem_iUnion.mpr ⟨d.2,hxC⟩
  have h : periodicGraphEdgePath γ p d t ∈ {z | D.score d.1 z = 0} := hG d.1 ▸ hxOwner
  refine ⟨h,fun l hl hs ↦ ?_⟩
  have hs' : periodicGraphEdgePath γ p d t ∈ {z | D.score l z = 0} := hs
  exact disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph d l hl)
    hxO ((hG l).symm ▸ hs')

omit [FiniteDimensional ℝ E] in
/-- One genuine incidence at one parameter produces the single
continuous lifted shore along the entire common-refined regular
original subedge. Score labels and all-parameter incidence are
derived from the same physical subdivision. -/
public theorem exists_common_originalEdge_germLift_of_incidence (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) (j : ℕ)
    (hChart : F.chart f = materialComplexChart (S.charts j))
    (hMin : PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    {γ : Option (Fin D.n) → ℝ → M} {a b : Option (Fin D.n) → ℝ}
    {G : Option (Fin D.n) → Set M} {n : Option (Fin D.n) → ℕ} {p : ∀ i, Fin (n i+1) → ℝ}
    (graph : MaterialPeriodicSubdivision γ a b G n p)
    (hG : ∀ i, G i = {z | D.score i z = 0})
    {V : Set M} {m : (Σ i, Fin (n i)) ⊕ F.Cut → ℕ} {q : ∀ i, Fin (m i+1) → ℝ}
    (data : MaterialIntervalSubdivision (Sum.elim (periodicGraphEdgePath γ p) F.path) V m q)
    (d : Σ i, Fin (n i)) (k : Fin (m (Sum.inl d))) (t₀ : I°)
    (hIncident : periodicGraphEdgePath (Sum.elim (periodicGraphEdgePath γ p) F.path) q
      ⟨Sum.inl d,k⟩ t₀.val ∈ closure (connectedComponentIn U (F.representative f).val)) :
    let path := periodicGraphEdgePath (Sum.elim (periodicGraphEdgePath γ p) F.path) q ⟨Sum.inl d,k⟩
    ∃ L : I° → MaterialCutOpen (F.finalFace f), Continuous L ∧
      (∀ t, (L t).project.val = path t.val) ∧
      (∀ (t : I°) (z : MaterialCutOpen (F.finalFace f)),
        z.project.val = path t.val → z = L t) ∧
      (∀ t, L t ∈ MaterialCutOpen.boundary (F.finalFace f)) := by
  intro path
  let L := path '' I°
  have hActive (x : M) (hx : x ∈ L) : D.score d.1 x = 0 ∧ ∀ l, l ≠ d.1 → D.score l x ≠ 0 :=
    D.active_score_on_common_refined_original_edge F graph hG data d k (data.interior ⟨Sum.inl d,k⟩ ▸ hx)
  obtain ⟨L',hL,hProj,hUniq,hFront⟩ := D.exists_originalEdge_germLift_of_one_incident_point
    hr hC2 F f j hChart hMin data d k d.1 ⟨t₀,hIncident⟩
    (fun t ↦ (hActive _ (mem_image_of_mem _ t.property)).1)
    (fun t ↦ (hActive _ (mem_image_of_mem _ t.property)).2)
  exact ⟨L',hL,hProj,hUniq,fun t ↦ (hFront t).1⟩

end LeanGeometry.Ilmanen1995.RegularBallCoordinateArrangement
