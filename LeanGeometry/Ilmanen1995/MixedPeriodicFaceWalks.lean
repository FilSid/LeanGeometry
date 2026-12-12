module

public import LeanGeometry.Ilmanen1995.PeriodicVertexRays
public import LeanGeometry.Ilmanen1995.TransverseCornerCharts
public import LeanGeometry.Ilmanen1995.PrescribedBoundaryCircleArrangement
public import LeanGeometry.Ilmanen1995.MixedArrangementCrossingCharts

/-! # Closed face walks on an actual subdivided material graph -/

namespace LeanGeometry.Ilmanen1995

open Equiv Function Set
open scoped ContDiff

/-- A closed edge with its original parametrization and both endpoint copies. -/
@[expose] public def periodicGraphClosedEdge {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (d : Σ i, Fin (n i)) : Set X :=
  γ d.1 '' Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ)

/-- The open material edge omits both parameter endpoints. -/
@[expose] public def periodicGraphOpenEdge {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (d : Σ i, Fin (n i)) : Set X :=
  γ d.1 '' Ioo (p d.1 d.2.castSucc) (p d.1 d.2.succ)

/-- The material endpoints of an edge with a fixed parameter label. -/
@[expose] public def periodicGraphEdgeEndpoints {ι X : Type*} {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (d : Σ i, Fin (n i)) : Set X :=
  {periodicEdgeEndpoint γ p (d, false), periodicEdgeEndpoint γ p (d, true)}

/-- The data furnished by the finite periodic edge subdivision, with its
unchanged material curves and exact intersections of closed edges. -/
public structure MaterialPeriodicSubdivision {ι X : Type*} [TopologicalSpace X]
    (γ : ι → ℝ → X) (a b : ι → ℝ) (B : ι → Set X)
    (n : ι → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ) : Prop where
  continuous (i : ι) : Continuous (γ i)
  period_injective (i : ι) : InjOn (γ i) (Ioc (a i) (b i))
  period_seam (i : ι) : γ i (b i) = γ i (a i)
  size (i : ι) : 2 ≤ n i
  increasing (i : ι) : StrictMono (p i)
  first (i : ι) : p i 0 = a i
  last (i : ι) : p i (Fin.last (n i)) = b i
  cover (i : ι) : B i = ⋃ d : Fin (n i), periodicGraphClosedEdge γ p ⟨i, d⟩
  embed (d : Σ i, Fin (n i)) :
    Topology.IsClosedEmbedding (fun t : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) ↦ γ d.1 t.val)
  avoid_end (d e : Σ i, Fin (n i)) :
    Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphEdgeEndpoints γ p e)
  meet (d e : Σ i, Fin (n i)) (hne : d ≠ e) :
    periodicGraphClosedEdge γ p d ∩ periodicGraphClosedEdge γ p e =
      periodicGraphEdgeEndpoints γ p d ∩ periodicGraphEdgeEndpoints γ p e
  next (i : ι) (d : Fin (n i)) :
    γ i (p i d.succ) = γ i (p i (finRotate (n i) d).castSucc)

/-- Generate the material subdivision directly from the actual periods.
Optional marked points of each carrier remain marked by its subdivision. -/
public theorem exists_materialPeriodicSubdivision {ι X : Type*} [Finite ι]
    [TopologicalSpace X] [T2Space X] (γ : ι → ℝ → X) (a b : ι → ℝ)
    (hab : ∀ i, a i < b i) (hγ : ∀ i, Continuous (γ i))
    (hInj : ∀ i, InjOn (γ i) (Ioc (a i) (b i)))
    (hClosed : ∀ i, γ i (b i) = γ i (a i))
    (B : ι → Set X) (hB : ∀ i, B i = γ i '' Ioc (a i) (b i))
    (hFinite : ∀ i j, i ≠ j → (B i ∩ B j).Finite) {P : Set X} (hP : P.Finite) :
    ∃ (n : ι → ℕ) (p : ∀ i, Fin (n i + 1) → ℝ), MaterialPeriodicSubdivision γ a b B n p ∧
      ∀ i, P ∩ B i ⊆ range (γ i ∘ p i) := by
  have hf (i j : ι) (hne : i ≠ j) : (γ i '' Ioc (a i) (b i) ∩ γ j '' Ioc (a j) (b j)).Finite := by
    rw [← hB i, ← hB j]
    exact hFinite i j hne
  obtain ⟨n, p, hn, hCover, hP', hEmbed, _, hAvoid, hMeet, hNext⟩ :=
    exists_finite_periodic_edge_subdivision γ a b hab hγ hInj hClosed hf hP
  refine ⟨n, p, ⟨hγ, hInj, hClosed, fun i ↦ (hn i).1, fun i ↦ (hn i).2.1,
    fun i ↦ (hn i).2.2.1, fun i ↦ (hn i).2.2.2, ?_, hEmbed, hAvoid, hMeet, hNext⟩, ?_⟩
  · intro i
    rw [hB]
    exact hCover i
  · intro i
    rw [hB]
    exact hP' i

section PureGraphFacts
variable {ι X : Type*} {γ : ι → ℝ → X} {n : ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}

private theorem graph_openEdge_subset_closed (d : Σ i, Fin (n i)) :
    periodicGraphOpenEdge γ p d ⊆ periodicGraphClosedEdge γ p d :=
  image_mono Ioo_subset_Icc_self

private theorem periodic_endpoint_mem_closedEdge (d : (Σ i, Fin (n i)) × Bool)
    (h : p d.1.1 d.1.2.castSucc ≤ p d.1.1 d.1.2.succ) :
    periodicEdgeEndpoint γ p d ∈ periodicGraphClosedEdge γ p d.1 := by
  rcases d with ⟨d, s⟩
  cases s
  · exact mem_image_of_mem _ (left_mem_Icc.mpr h)
  · exact mem_image_of_mem _ (right_mem_Icc.mpr h)

private theorem periodic_endpoint_mem_edgeEndpoints (d : (Σ i, Fin (n i)) × Bool) :
    periodicEdgeEndpoint γ p d ∈ periodicGraphEdgeEndpoints γ p d.1 := by
  rcases d with ⟨d, s⟩
  cases s
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_singleton _)

end PureGraphFacts

section GraphFacts

variable {ι X : Type*} [TopologicalSpace X]
  {γ : ι → ℝ → X} {a b : ι → ℝ} {B : ι → Set X}
  {n : ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ a b B n p)

include graph

private theorem graph_edge_lt (d : Σ i, Fin (n i)) :
    p d.1 d.2.castSucc < p d.1 d.2.succ :=
  graph.increasing d.1 Fin.castSucc_lt_succ

private theorem graph_edge_inj (d : Σ i, Fin (n i)) :
    InjOn (γ d.1) (Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ)) :=
  fun _ h₁ _ h₂ h ↦ congrArg Subtype.val ((graph.embed d).injective
    (show (fun t : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) ↦ γ d.1 t.val) ⟨_, h₁⟩ =
      (fun t : Icc (p d.1 d.2.castSucc) (p d.1 d.2.succ) ↦ γ d.1 t.val) ⟨_, h₂⟩ from h))

private theorem graph_closedEdge_subset (d : Σ i, Fin (n i)) :
    periodicGraphClosedEdge γ p d ⊆ B d.1 := by
  rw [graph.cover d.1]
  exact subset_iUnion (fun j ↦ periodicGraphClosedEdge γ p ⟨d.1, j⟩) d.2

private theorem graph_end_to_edge_injective (x : X) :
    Injective (fun d : {d // periodicEdgeEndpoint γ p d = x} ↦ d.val.1) := by
  rintro ⟨⟨d, s⟩, hd⟩ ⟨⟨e, t⟩, he⟩ h
  change d = e at h
  subst e
  apply Subtype.ext
  change (d, s) = (d, t)
  by_cases hst : s = t
  · rw [hst]
  · exfalso
    have hlt := graph_edge_lt graph d
    have hγ : γ d.1 (p d.1 d.2.castSucc) ≠ γ d.1 (p d.1 d.2.succ) := fun hc ↦
      hlt.ne (graph_edge_inj graph d (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hc)
    cases s <;> cases t
    · exact hst rfl
    · exact hγ (hd.trans he.symm)
    · exact hγ (he.trans hd.symm)
    · exact hst rfl

/-- The open edge of a subdivided curve meets no other carrier. -/
public theorem materialPeriodicSubdivision_openEdge_owner
    (d : Σ i, Fin (n i)) (i : ι) (hi : i ≠ d.1) :
    Disjoint (periodicGraphOpenEdge γ p d) (B i) := by
  refine disjoint_left.mpr ?_
  intro x hd hx
  rw [graph.cover i] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have hne : d ≠ ⟨i, j⟩ := fun hc ↦ hi (congrArg Sigma.fst hc).symm
  have hh : x ∈ periodicGraphEdgeEndpoints γ p d ∩ periodicGraphEdgeEndpoints γ p ⟨i, j⟩ :=
    (graph.meet d ⟨i, j⟩ hne) ▸ ⟨graph_openEdge_subset_closed d hd, hj⟩
  exact disjoint_left.mp (graph.avoid_end d d) hd hh.1

private theorem graph_disjoint_openEdges (d e : Σ i, Fin (n i)) (hne : d ≠ e) :
    Disjoint (periodicGraphOpenEdge γ p d) (periodicGraphOpenEdge γ p e) := by
  refine disjoint_left.mpr ?_
  intro x hd he
  have hh : x ∈ periodicGraphEdgeEndpoints γ p d ∩ periodicGraphEdgeEndpoints γ p e :=
    (graph.meet d e hne) ▸ ⟨graph_openEdge_subset_closed d hd, graph_openEdge_subset_closed e he⟩
  exact disjoint_left.mp (graph.avoid_end d d) hd hh.1

private theorem graph_marked_support (i : ι) : range (γ i ∘ p i) ⊆ B i := by
  rintro _ ⟨k, rfl⟩
  have hi : 0 < n i := by have := graph.size i; omega
  refine Fin.cases ?_ (fun d ↦ ?_) k
  · let d : Fin (n i) := ⟨0, hi⟩
    have h₀ : d.castSucc = 0 := rfl
    have h : γ i (p i d.castSucc) ∈ B i := graph_closedEdge_subset graph ⟨i, d⟩
      (periodic_endpoint_mem_closedEdge (⟨i, d⟩, false) (graph_edge_lt graph ⟨i, d⟩).le)
    rwa [h₀] at h
  · exact graph_closedEdge_subset graph ⟨i, d⟩
      (periodic_endpoint_mem_closedEdge (⟨i, d⟩, true) (graph_edge_lt graph ⟨i, d⟩).le)

private theorem graph_vertex_marked_iff_owner (x : X) (hx : x ∈ range (periodicEdgeEndpoint γ p))
    (i : ι) : x ∈ range (γ i ∘ p i) ↔ x ∈ B i := by
  refine ⟨fun h ↦ graph_marked_support graph i h, ?_⟩
  obtain ⟨d, rfl⟩ := hx
  intro h
  by_cases hi : i = d.1.1
  · subst i
    refine ⟨if d.2 then d.1.2.succ else d.1.2.castSucc, ?_⟩
    unfold periodicEdgeEndpoint
    cases d.2 <;> rfl
  · rw [graph.cover i] at h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    have hne : d.1 ≠ ⟨i, j⟩ := fun hc ↦ hi (congrArg Sigma.fst hc).symm
    have hEnd := periodic_endpoint_mem_closedEdge (γ := γ) d (graph_edge_lt graph d.1).le
    have hBoth : periodicEdgeEndpoint γ p d ∈
        periodicGraphEdgeEndpoints γ p d.1 ∩ periodicGraphEdgeEndpoints γ p ⟨i, j⟩ :=
      (graph.meet _ _ hne) ▸ ⟨hEnd, hj⟩
    rcases (mem_insert_iff.mp hBoth.2) with hFirst | hLast
    · exact ⟨j.castSucc, hFirst.symm⟩
    · exact ⟨j.succ, (mem_singleton_iff.mp hLast).symm⟩

/-- At a material vertex the two ends on each genuine incident carrier
are exactly the two parameter directions given by the periodic subdivision. -/
public theorem materialPeriodicSubdivision_end_labels {x : X}
    (hx : x ∈ range (periodicEdgeEndpoint γ p)) :
    ∃ label : {d // periodicEdgeEndpoint γ p d = x} ≃ ({i // x ∈ B i} × Bool),
      ∀ d, (label d).1.val = d.val.1.1 ∧ (label d).2 = d.val.2 := by
  obtain ⟨label, hLabels⟩ := exists_periodicEdgeEndFiberEquiv γ p a b
    (fun i ↦ by have := graph.size i; omega) graph.increasing graph.first graph.last
    graph.period_injective graph.period_seam graph.next x
  let owners : {i // x ∈ range (γ i ∘ p i)} ≃ {i // x ∈ B i} :=
    Equiv.subtypeEquivRight (fun i ↦ graph_vertex_marked_iff_owner graph x hx i)
  exact ⟨label.trans (Equiv.prodCongr owners (Equiv.refl Bool)), hLabels⟩

end GraphFacts

/-- Actual incidence of a physical edge side with a complementary face
of the graph. The owner fixes the global meaning of the side Boolean. -/
@[expose] public def materialGraphFaceIncidence {ι X : Type*} [TopologicalSpace X] {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (S : Set X)
    (Q : ι → Bool → Set X) (seed : X) : Set ((Σ i, Fin (n i)) × Bool) :=
  {d | (periodicGraphOpenEdge γ p d.1 ∩ closure (connectedComponentIn S seed ∩ Q d.1.1 d.2)).Nonempty}

/-- A vertex chart of the actual crossing. An axis Boolean identifies
the vertical axis when true. Side signs are those of the original level
or radius functions, as read in this chart. -/
public structure MaterialGraphCrossingChart {ι X : Type*} [TopologicalSpace X]
    (B : ι → Set X) (S : Set X) (Q : ι → Bool → Set X) (v : X) (owner : Bool → ι) where
  chart : OpenPartialHomeomorph X (ℝ × ℝ)
  radius : ℝ
  radius_pos : 0 < radius
  center_mem : v ∈ chart.source
  center_eq : chart v = (0, 0)
  target_eq : chart.target = Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  trace (axis : Bool) (z : X) (hz : z ∈ chart.source) :
    z ∈ B (owner axis) ↔ if axis then (chart z).1 = 0 else (chart z).2 = 0
  complement (z : ℝ × ℝ) (hz : z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius) :
    chart.symm z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0
  side (axis sign : Bool) (z : ℝ × ℝ) (hz : z ∈ Ioo (-radius) radius ×ˢ Ioo (-radius) radius) :
    chart.symm z ∈ Q (owner axis) sign ↔ (if axis then z.1 else z.2) ∈ crossingOpenHalf radius sign

/-- A regular node has one pair of connected local sides, with their
wall along the actual graph complement. -/
public def MaterialGraphRegularNeighborhood {X : Type*} [TopologicalSpace X]
    (S : Set X) (Q : Bool → Set X) (v : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ v ∈ W ∧ ∀ s,
    W ∩ Q s ⊆ S ∧ IsPreconnected (W ∩ Q s) ∧ W \ S ⊆ closure (W ∩ Q s)

section ChartAssembly

variable {ι X : Type*} [TopologicalSpace X]
  {γ : ι → ℝ → X} {a b : ι → ℝ} {B : ι → Set X}
  {n : ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
  (graph : MaterialPeriodicSubdivision γ a b B n p) (S : Set X) (Q : ι → Bool → Set X)

local notation "Ends" => fun x ↦ {d // periodicEdgeEndpoint γ p d = x}
local notation "Inc" => materialGraphFaceIncidence γ p S Q

include graph

private theorem regular_graph_vertex_turn [T2Space X]
    (hOutside : ∀ i, Disjoint (B i) S)
    (hProp : ∀ seed d s, (d,s) ∈ Inc seed →
      periodicGraphClosedEdge γ p d ⊆ closure (connectedComponentIn S seed ∩ Q d.1 s))
    (v : X) (i : ι) (ray : Ends v ≃ Bool)
    (hOwner : ∀ d : Ends v, d.val.1.1 = i)
    (hW : MaterialGraphRegularNeighborhood S (Q i) v) :
    ∃ (turn : Perm (Ends v)) (after : Ends v → Bool), ∀ seed d,
      let g := turn d
      (g.val.1, !(after g)) ∈ Inc seed ↔ (d.val.1, after d) ∈ Inc seed := by
  obtain ⟨W, hWo, hvW, hSide⟩ := hW
  refine ⟨markedVertexRayRotation ray, ray, fun seed d ↦ ?_⟩
  exact markedVertexRayRotation_incidence ray (Equiv.refl Bool)
    (fun d s ↦ (d.val.1, s) ∈ Inc seed)
    (fun s ↦ v ∈ closure (connectedComponentIn S seed ∩ Q i s)) (fun d s ↦ by
      let e := d.val.1
      have he : e.1 = i := hOwner d
      have hClosure := closure_open_edge_image_eq_closed_edge (graph.continuous e.1) (graph_edge_lt graph e)
      change closure (periodicGraphOpenEdge γ p e) = periodicGraphClosedEdge γ p e at hClosure
      have hv : v ∈ closure (periodicGraphOpenEdge γ p e) := by
        rw [hClosure, ← d.property]
        exact periodic_endpoint_mem_closedEdge d.val (graph_edge_lt graph e).le
      have hCompl : periodicGraphOpenEdge γ p e ⊆ Sᶜ :=
        fun x hx hxS ↦ disjoint_left.mp (hOutside e.1) (graph_closedEdge_subset graph e
          (graph_openEdge_subset_closed e hx)) hxS
      have hD := edge_side_incidence_iff_of_regular_endpoint hv hCompl hWo hvW
        (hSide s).1 (hSide s).2.1 (hSide s).2.2 seed
      change (periodicGraphOpenEdge γ p e ∩ closure (connectedComponentIn S seed ∩ Q e.1 s)).Nonempty ↔ _
      rw [he]
      exact hD (fun h ↦ by
        have hPhysical : (e,s) ∈ Inc seed := by
          change (periodicGraphOpenEdge γ p e ∩ closure (connectedComponentIn S seed ∩ Q e.1 s)).Nonempty
          rwa [he]
        have hc := hProp seed e s hPhysical
        rw [he] at hc
        rwa [hClosure])) d

private theorem crossing_graph_vertex_turn
    (hProp : ∀ seed d s, (d,s) ∈ Inc seed →
      periodicGraphClosedEdge γ p d ⊆ closure (connectedComponentIn S seed ∩ Q d.1 s))
    (v : X) (owners : Bool ≃ {i // v ∈ B i})
    (endLabel : Ends v ≃ Bool × Bool)
    (hOwner : ∀ d, (owners (endLabel d).1).val = d.val.1.1 ∧ (endLabel d).2 = d.val.2)
    (chart : MaterialGraphCrossingChart B S Q v (fun axis ↦ (owners axis).val)) :
    ∃ (turn : Perm (Ends v)) (after : Ends v → Bool), ∀ seed d,
      let g := turn d
      (g.val.1, !(after g)) ∈ Inc seed ↔ (d.val.1, after d) ∈ Inc seed := by
  let e := chart.chart
  let R := chart.radius
  let edgeOf (d : Ends v) := periodicGraphOpenEdge γ p d.val.1
  have hPair (axis : Bool) : ∃ pos : Bool,
      (∃ t ∈ crossingOpenHalf R pos,
        e.symm (crossingChartAxisPoint axis t) ∈ edgeOf (endLabel.symm (axis, false))) ∧
      (∃ t ∈ crossingOpenHalf R (!pos),
        e.symm (crossingChartAxisPoint axis t) ∈ edgeOf (endLabel.symm (axis, true))) := by
    let endAt (k : Bool) := endLabel.symm (axis, k)
    let edge (k : Bool) := (endAt k).val.1
    let L (k : Bool) := p (edge k).1 (edge k).2.castSucc
    let U (k : Bool) := p (edge k).1 (edge k).2.succ
    have hSameOwner (k : Bool) : (edge k).1 = (owners axis).val := by
      have h := (hOwner (endAt k)).1
      rw [show endLabel (endAt k) = (axis,k) from endLabel.apply_symm_apply _] at h
      exact h.symm
    have hDistinct : edge false ≠ edge true := by
      intro h
      have hh := graph_end_to_edge_injective graph v h
      have h' := congrArg endLabel hh
      simp only [endAt, apply_symm_apply, Prod.mk.injEq, true_and, Bool.false_eq_true] at h'
    exact exists_opposite_chart_rays_of_embedded_edge_endpoints e chart.target_eq.subset axis
      (fun k ↦ γ (edge k).1) L U (fun k ↦ (endAt k).val.2)
      (fun k ↦ graph_edge_lt graph (edge k)) (fun k ↦ graph.continuous (edge k).1)
      (fun k ↦ graph_edge_inj graph (edge k))
      (fun k ↦ by
        change periodicEdgeEndpoint γ p (endAt k).val ∈ e.source
        rw [(endAt k).property]
        exact chart.center_mem)
      (fun k ↦ by
        change e (periodicEdgeEndpoint γ p (endAt k).val) = (0, 0)
        rw [(endAt k).property]
        exact chart.center_eq)
      (fun k z hz hs ↦ (chart.trace axis z hs).mp (hSameOwner k ▸
        graph_closedEdge_subset graph (edge k) (graph_openEdge_subset_closed (edge k) hz)))
      (graph_disjoint_openEdges graph _ _ hDistinct)
  obtain ⟨ray, hRays⟩ := exists_crossing_chart_ray_labels endLabel e R edgeOf hPair
  refine ⟨crossingVertexRayRotation ray, fun d ↦ crossingChartRayAfter (ray d), fun seed d ↦ ?_⟩
  exact crossingVertexRayRotation_incidence_of_chart ray (fun _ ↦ Equiv.refl Bool)
    e chart.radius_pos chart.target_eq.symm.subset S chart.complement
    (fun d s ↦ Q d.val.1.1 s) (fun d s z hz ↦ by
      have hAxis := (hRays d).1
      have hOwn := congrArg (fun s ↦ (owners s).val) hAxis
      rw [(hOwner d).1] at hOwn
      exact hOwn ▸ chart.side (ray d).1 s z hz)
    seed edgeOf (fun d ↦ (hRays d).2)
    (fun d s h ↦ (graph_openEdge_subset_closed d.val.1).trans (hProp seed d.val.1 s h)) d

end ChartAssembly

/-- A single choice of rotations works for every face of this material
graph. Rotations and physical-side phases are attached to vertex fibers. -/
public structure MaterialGraphFaceWalkOrder {ι X : Type*} [TopologicalSpace X] {n : ι → ℕ}
    (γ : ι → ℝ → X) (p : ∀ i, Fin (n i + 1) → ℝ) (S : Set X) (Q : ι → Bool → Set X) where
  rotate (v : X) : Perm {d // periodicEdgeEndpoint γ p d = v}
  after : (Σ i, Fin (n i)) × Bool → Bool
  same_corner (seed v : X) (d : {d // periodicEdgeEndpoint γ p d = v}) :
    let g := (rotate v d).val
    (g.1, !(after g)) ∈ materialGraphFaceIncidence γ p S Q seed ↔
      (d.val.1, after d.val) ∈ materialGraphFaceIncidence γ p S Q seed

/-- Construct the common order for the actual edge subdivision from
connected regular neighborhoods and geometric crossing charts. The proof
selects the actual edge ends, finds their opposite chart ray representatives,
and derives geometric corner invariance simultaneously for every face. -/
public theorem exists_materialGraphFaceWalkOrder {ι X : Type*}
    [TopologicalSpace X] [T2Space X]
    {γ : ι → ℝ → X} {a b : ι → ℝ} {B : ι → Set X}
    {n : ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
    (graph : MaterialPeriodicSubdivision γ a b B n p) (S : Set X) (Q : ι → Bool → Set X)
    (hOutside : ∀ i, Disjoint (B i) S)
    (hTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (B i) (B j ∩ B k))
    (hProp : ∀ seed d s, (d,s) ∈ materialGraphFaceIncidence γ p S Q seed →
      periodicGraphClosedEdge γ p d ⊆ closure (connectedComponentIn S seed ∩ Q d.1 s))
    (hRegular : ∀ v i, v ∈ B i → (∀ j, j ≠ i → v ∉ B j) →
      MaterialGraphRegularNeighborhood S (Q i) v)
    (hCrossing : ∀ v i j, i ≠ j → v ∈ B i → v ∈ B j →
      (∀ k, k ≠ i → k ≠ j → v ∉ B k) →
      Nonempty (MaterialGraphCrossingChart B S Q v (fun axis ↦ if axis then i else j))) :
    Nonempty (MaterialGraphFaceWalkOrder γ p S Q) := by
  classical
  have hVertex (v : X) :
      ∃ (turn : Perm {d // periodicEdgeEndpoint γ p d = v})
        (after : {d // periodicEdgeEndpoint γ p d = v} → Bool), ∀ seed d,
        let g := turn d
        (g.val.1, !(after g)) ∈ materialGraphFaceIncidence γ p S Q seed ↔
          (d.val.1, after d) ∈ materialGraphFaceIncidence γ p S Q seed := by
    by_cases hv : v ∈ range (periodicEdgeEndpoint γ p)
    · obtain ⟨label, hLabel⟩ := materialPeriodicSubdivision_end_labels graph hv
      let ownerSet := {i // v ∈ B i}
      obtain ⟨d, hd⟩ := hv
      let i := d.1.1
      have hi : v ∈ B i := hd ▸ graph_closedEdge_subset graph d.1
        (periodic_endpoint_mem_closedEdge d (graph_edge_lt graph d.1).le)
      by_cases hMore : ∃ j, j ≠ i ∧ v ∈ B j
      · obtain ⟨j, hji, hj⟩ := hMore
        have hNoThird (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : v ∉ B k :=
          fun hk ↦ disjoint_left.mp (hTriple i j k hji.symm hki.symm hkj.symm) hi ⟨hj, hk⟩
        let own (axis : Bool) : ownerSet := if axis then ⟨i, hi⟩ else ⟨j, hj⟩
        have hBij : Bijective own := by
          constructor
          · intro x y he
            cases x <;> cases y
            · rfl
            · exact False.elim (hji (congrArg Subtype.val he))
            · exact False.elim (hji (congrArg Subtype.val he).symm)
            · rfl
          · rintro ⟨k, hk⟩
            by_cases hki : k = i
            · exact ⟨true, Subtype.ext hki.symm⟩
            · have hkj : k = j := by by_contra! h; exact hNoThird k hki h hk
              exact ⟨false, Subtype.ext hkj.symm⟩
        let owners := Equiv.ofBijective own hBij
        let endLabel := label.trans (Equiv.prodCongr owners.symm (Equiv.refl Bool))
        have hOwner (d : {d // periodicEdgeEndpoint γ p d = v}) :
            (owners (endLabel d).1).val = d.val.1.1 ∧ (endLabel d).2 = d.val.2 := by
          have hA : owners (endLabel d).1 = (label d).1 := owners.apply_symm_apply _
          exact ⟨(congrArg Subtype.val hA).trans (hLabel d).1, (hLabel d).2⟩
        obtain ⟨chart⟩ := hCrossing v i j hji.symm hi hj hNoThird
        have hOwn : (fun axis ↦ (owners axis).val) = fun axis ↦ if axis then i else j := by
          funext axis
          cases axis <;> rfl
        exact crossing_graph_vertex_turn graph S Q hProp v owners endLabel hOwner (hOwn.symm ▸ chart)
      · have hOne (j : ι) (hj : j ≠ i) : v ∉ B j := fun h ↦ hMore ⟨j, hj, h⟩
        have hSingle : Subsingleton ownerSet := ⟨fun j k ↦ by
          have hj : j.val = i := by by_contra! hn; exact hOne j hn j.property
          have hk : k.val = i := by by_contra! hn; exact hOne k hn k.property
          exact Subtype.ext (hj.trans hk.symm)⟩
        let toBool : ownerSet × Bool ≃ Bool :=
          { toFun := Prod.snd
            invFun := fun s ↦ (⟨i, hi⟩, s)
            left_inv := fun y ↦ Prod.ext (hSingle.elim _ _) rfl
            right_inv := fun _ ↦ rfl }
        exact regular_graph_vertex_turn graph S Q hOutside hProp v i (label.trans toBool)
          (fun d ↦ ((hLabel d).1).symm.trans
            (congrArg Subtype.val (hSingle.elim (label d).1 ⟨i,hi⟩))) (hRegular v i hi hOne)
    · exact ⟨Equiv.refl _, fun _ ↦ false, fun _ d ↦ (hv ⟨d.val,d.property⟩).elim⟩
  choose turn phase hLocal using hVertex
  let after (d : (Σ i, Fin (n i)) × Bool) := phase (periodicEdgeEndpoint γ p d) ⟨d,rfl⟩
  refine ⟨⟨turn, after, ?_⟩⟩
  have hAfter (v : X) (d : {d // periodicEdgeEndpoint γ p d = v}) :
      after d.val = phase v d := by
    rcases d with ⟨d, hd⟩
    subst v
    rfl
  intro seed v d
  dsimp only
  rw [hAfter v (turn v d), hAfter v d]
  exact hLocal v seed d

/-- Incident signed material edges split into their complete face walk
classes for the actual rotation order. -/
public def materialGraphFaceWalkEquiv {ι X : Type*} [TopologicalSpace X] {n : ι → ℕ}
    {γ : ι → ℝ → X} {p : ∀ i, Fin (n i + 1) → ℝ} {S : Set X} {Q : ι → Bool → Set X}
    (order : MaterialGraphFaceWalkOrder γ p S Q) (seed : X) :
    let successor := edgeSideSuccessor (periodicEdgeEndpoint γ p) order.rotate order.after
    let incident := materialGraphFaceIncidence γ p S Q seed
    {f : PeriodicEdgeSide (Σ i, Fin (n i)) // (f.1.1, f.2) ∈ incident} ≃
      Σ c : {c : EdgeSideOrbit successor // ∃ f : PeriodicEdgeSide (Σ i, Fin (n i)),
        edgeSideOrbitOf successor f = c ∧ (f.1.1, f.2) ∈ incident},
        {f // edgeSideOrbitOf successor f = c.val} :=
  periodicVertexIncidence_faceOrbitEquiv γ p order.rotate order.after
    (materialGraphFaceIncidence γ p S Q seed) (order.same_corner seed)

/-- Each class incident on an actual material face is a finite closed
walk. The data remembers every signed edge occurrence and matches the
next edge tail to the actual material endpoint reached by this edge. -/
public theorem exists_materialGraphFaceClosedWalk {ι X : Type*} [Finite ι]
    [TopologicalSpace X] {n : ι → ℕ}
    {γ : ι → ℝ → X} {p : ∀ i, Fin (n i + 1) → ℝ} {S : Set X} {Q : ι → Bool → Set X}
    (order : MaterialGraphFaceWalkOrder γ p S Q) (seed : X)
    (c : EdgeSideOrbit (edgeSideSuccessor (periodicEdgeEndpoint γ p) order.rotate order.after))
    (hIncident : ∃ f : PeriodicEdgeSide (Σ i, Fin (n i)),
      edgeSideOrbitOf (edgeSideSuccessor (periodicEdgeEndpoint γ p) order.rotate order.after) f = c ∧
        (f.1.1, f.2) ∈ materialGraphFaceIncidence γ p S Q seed) :
    let vertex := periodicEdgeEndpoint γ p
    let successor := edgeSideSuccessor vertex order.rotate order.after
    ∃ k : ℕ, 0 < k ∧ ∃ e : Fin k ≃ {f // edgeSideOrbitOf successor f = c},
      ∀ j, (e (finRotate k j)).val = successor (e j).val ∧
        vertex (e (finRotate k j)).val.1 = vertex (edgeSideAcross (Σ i, Fin (n i)) (e j).val).1 ∧
        ((e j).val.1.1, (e j).val.2) ∈ materialGraphFaceIncidence γ p S Q seed := by
  obtain ⟨k, hk, e, he⟩ := exists_finite_closed_periodic_edgeSideOrbit γ p order.rotate order.after c
  obtain ⟨f, hf, hfI⟩ := hIncident
  have hAfter := fun d ↦ order.same_corner seed (periodicEdgeEndpoint γ p d) ⟨d, rfl⟩
  have hCorner := edgeSideCorner_mem_iff_of_after
    (vertexEdgeEndRotation (periodicEdgeEndpoint γ p) order.rotate) order.after
      (materialGraphFaceIncidence γ p S Q seed) hAfter
  exact ⟨k, hk, e, fun j ↦ ⟨(he j).1, (he j).2,
    (edgeSideOrbit_mem_iff (periodicEdgeEndpoint γ p) order.rotate order.after _ hCorner
      ((e j).property.trans hf.symm)).mpr hfI⟩⟩

section MixedGraph

variable {κ ι M : Type*} [TopologicalSpace M]

/-- The full obstacle set consists of the prescribed material level and
the material coordinate circles. The face ambient set is its complement
within the open region under consideration. -/
@[expose] public noncomputable def mixedMaterialGraphComplement
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (U : Set M) (f : M → ℝ) (t : ℝ) : Set M :=
  U \ ({y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j))

/-- A signed side uses the original prescribed scalar or the original
circle's chart radius. The physical label survives every vertex chart. -/
@[expose] public def mixedMaterialGraphSide
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (f : M → ℝ) (t : ℝ) (i : κ ⊕ ι) (s : Bool) : Set M :=
  i.elim (fun _ ↦ if s then {y | t < f y} else {y | f y < t})
    (fun j ↦ coordinateCircleSide (d j) (c j) (r j) s)

/-- The signed scalar for the corresponding physical side. -/
@[expose] public noncomputable def mixedMaterialGraphSignedLevel
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (f : M → ℝ) (t : ℝ) (i : κ ⊕ ι) (y : M) : ℝ :=
  i.elim (fun _ ↦ f y - t) (fun j ↦ ‖d j y - c j‖ ^ 2 - (r j) ^ 2)

/-- Domain on which the signed side agrees with the signed scalar. -/
@[expose] public def mixedMaterialGraphSignedSource
    (d : ι → OpenPartialHomeomorph M ℂ) (i : κ ⊕ ι) : Set M :=
  i.elim (fun _ ↦ univ) (fun j ↦ (d j).source)

private theorem mixed_side_sign_iff
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (f : M → ℝ) (t : ℝ) (i : κ ⊕ ι) (s : Bool) {z : M} (hz : z ∈ mixedMaterialGraphSignedSource d i) :
    z ∈ mixedMaterialGraphSide d c r f t i s ↔
      if s then 0 < mixedMaterialGraphSignedLevel d c r f t i z
      else mixedMaterialGraphSignedLevel d c r f t i z < 0 := by
  cases i with
  | inl i =>
    cases s
    · exact sub_lt_zero.symm
    · exact sub_pos.symm
  | inr j =>
    have hSrc : z ∈ (d j).source := hz
    cases s
    · change z ∈ (d j).source ∩ {y | dist (d j y) (c j) < r j} ↔
        ‖d j z - c j‖ ^ 2 - (r j) ^ 2 < 0
      rw [mem_inter_iff, sub_lt_zero, sq_lt_sq₀ (norm_nonneg _) (hr j).le, ← dist_eq_norm]
      exact and_iff_right hSrc
    · change z ∈ (d j).source ∩ {y | r j < dist (d j y) (c j)} ↔
        0 < ‖d j z - c j‖ ^ 2 - (r j) ^ 2
      rw [mem_inter_iff, sub_pos, sq_lt_sq₀ (hr j).le (norm_nonneg _), ← dist_eq_norm]
      exact and_iff_right hSrc

private theorem mixed_box_sign_iff {R u : ℝ} (hu : u ∈ Ioo (-R) R) (s : Bool) :
    (if s then 0 < u else u < 0) ↔ u ∈ crossingOpenHalf R s := by
  cases s
  · exact ⟨fun h ↦ ⟨hu.1, h⟩, fun h ↦ h.2⟩
  · exact ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩

/-- Turn an actual signed-level crossing chart into its material graph
chart. The physical signs are identified using the original scalar and
the signed squared distances. -/
public def mixedMaterialLevelCrossing_graphChart
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    {U : Set M} (f : M → ℝ) (t : ℝ) (B : κ ⊕ ι → Set M)
    (hCover : ∀ x ∈ U, x ∈ ({y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)) ↔
      x ∈ ⋃ j, B j)
    {i j : κ ⊕ ι} {v : M}
    (chart : MaterialLevelCrossing B i j v
      (mixedMaterialGraphSignedLevel d c r f t i) (mixedMaterialGraphSignedLevel d c r f t j))
    (hSource : chart.chart.source ⊆ U ∩
      (mixedMaterialGraphSignedSource d i ∩ mixedMaterialGraphSignedSource d j)) :
    MaterialGraphCrossingChart B (mixedMaterialGraphComplement d c r U f t)
      (mixedMaterialGraphSide d c r f t) v (fun axis ↦ if axis then i else j) := by
  refine ⟨chart.chart, chart.radius, chart.radius_pos, chart.mem_source, chart.center, chart.target_eq,
    ?_, ?_, ?_⟩
  · intro axis z hz
    cases axis
    · exact (chart.axes z hz).2
    · exact (chart.axes z hz).1
  · intro z hz
    have hT : z ∈ chart.chart.target := chart.target_eq.symm ▸ hz
    have hS := chart.chart.map_target hT
    change chart.chart.symm z ∈ U ∧ ¬chart.chart.symm z ∈
      ({y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)) ↔ _
    rw [hCover _ (hSource hS).1, chart.graph _ hS, chart.chart.right_inv hT,
      and_iff_right (hSource hS).1, not_or]
  · intro axis sign z hz
    have hT : z ∈ chart.chart.target := chart.target_eq.symm ▸ hz
    have hS := chart.chart.map_target hT
    have hC := chart.coordinate_eq hS
    rw [chart.chart.right_inv hT] at hC
    cases axis
    · have he := congrArg Prod.snd hC
      exact (mixed_side_sign_iff d c r hr f t j sign (hSource hS).2.2).trans
        (he ▸ mixed_box_sign_iff hz.2 sign)
    · have he := congrArg Prod.fst hC
      exact (mixed_side_sign_iff d c r hr f t i sign (hSource hS).2.1).trans
        (he ▸ mixed_box_sign_iff hz.1 sign)

/-- Assemble the entire finite mixed level-and-circle graph. The open
edge propagation and the regular nodes use the actual sides of the defining
level and chart circles. At crossings the input is a geometric chart with
those same physical signed scalars. -/
public theorem exists_mixedMaterialGraphFaceWalkOrder [Finite ι] [T2Space M]
    (d : ι → OpenPartialHomeomorph M ℂ) (c : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ j, 0 < r j) (hSphere : ∀ j, Metric.sphere (c j) (r j) ⊆ (d j).target)
    {U : Set M} (hU : IsOpen U) (f : M → ℝ) (hf : Continuous f) (t : ℝ)
    (B : κ ⊕ ι → Set M)
    (hLevel : ∀ k, B (.inl k) ⊆ {y | f y = t})
    (hLevelCover : U ∩ {y | f y = t} ⊆ ⋃ k, B (.inl k))
    (hCircle : ∀ j, B (.inr j) = coordinateCircleCarrier (d j) (c j) (r j))
    (hInner : ∀ i, B i ⊆ U)
    (hTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Disjoint (B i) (B j ∩ B k))
    (hReg : ∀ v ∈ U, f v = t → ∃ e : OpenPartialHomeomorph M (ℝ × ℝ),
      v ∈ e.source ∧ ContDiffOn ℝ 1 (f ∘ e.symm) e.target ∧ fderiv ℝ (f ∘ e.symm) (e v) ≠ 0)
    {γ : κ ⊕ ι → ℝ → M} {a b : κ ⊕ ι → ℝ}
    {n : κ ⊕ ι → ℕ} {p : ∀ i, Fin (n i + 1) → ℝ}
    (graph : MaterialPeriodicSubdivision γ a b B n p)
    (hChart : ∀ v i j, i ≠ j → v ∈ B i → v ∈ B j →
      (∀ k, k ≠ i → k ≠ j → v ∉ B k) →
      ∃ e : MaterialLevelCrossing B i j v
        (mixedMaterialGraphSignedLevel d c r f t i) (mixedMaterialGraphSignedLevel d c r f t j),
        e.chart.source ⊆ U ∩ (mixedMaterialGraphSignedSource d i ∩ mixedMaterialGraphSignedSource d j)) :
    Nonempty (MaterialGraphFaceWalkOrder γ p (mixedMaterialGraphComplement d c r U f t)
      (mixedMaterialGraphSide d c r f t)) := by
  let S := mixedMaterialGraphComplement d c r U f t
  let Q : κ ⊕ ι → Bool → Set M := mixedMaterialGraphSide d c r f t
  let G := {y | f y = t} ∪ ⋃ j, coordinateCircleCarrier (d j) (c j) (r j)
  have hLClosed : IsClosed {y | f y = t} := isClosed_eq hf continuous_const
  have hBsubset (i : κ ⊕ ι) : B i ⊆ G := by
    intro y hy
    cases i with
    | inl k => exact Or.inl (hLevel k hy)
    | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, hCircle j ▸ hy⟩)
  have hCover (x : M) (hx : x ∈ U) : x ∈ G ↔ x ∈ ⋃ j, B j := by
    constructor
    · rintro (hxL | hxC)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (hLevelCover ⟨hx,hxL⟩)
        exact mem_iUnion.mpr ⟨.inl k, hk⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxC
        exact mem_iUnion.mpr ⟨.inr j, (hCircle j).symm ▸ hj⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hBsubset i hi
  have hLNot {y : M} (hy : y ∈ U) (hNo : ∀ k, y ∉ B (.inl k)) : f y ≠ t := by
    intro hyL
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hLevelCover ⟨hy,hyL⟩)
    exact hNo k hk
  have hProp (seed : M) (e : Σ i, Fin (n i)) (s : Bool)
      (he : (e,s) ∈ materialGraphFaceIncidence γ p S Q seed) :
      periodicGraphClosedEdge γ p e ⊆ closure (connectedComponentIn S seed ∩ Q e.1 s) := by
    have hIn (e : Σ i, Fin (n i)) {y : M} (hy : y ∈ periodicGraphOpenEdge γ p e) :
        y ∈ B e.1 := graph_closedEdge_subset graph e (graph_openEdge_subset_closed e hy)
    have hN (e : Σ i, Fin (n i)) {y : M} (hy : y ∈ periodicGraphOpenEdge γ p e) (i : κ ⊕ ι)
        (hi : i ≠ e.1) : y ∉ B i :=
      fun hyB ↦ disjoint_left.mp (materialPeriodicSubdivision_openEdge_owner graph e i hi) hy hyB
    rcases e with ⟨i,e⟩
    cases i with
    | inl k =>
      let E : Σ i, Fin (n i) := ⟨.inl k, e⟩
      have hEdge (y : M) (hy : y ∈ periodicGraphOpenEdge γ p E) : y ∈ U ∧ f y = t ∧
          ∀ j, y ∉ coordinateCircleCarrier (d j) (c j) (r j) :=
        ⟨hInner _ (hIn E hy), hLevel k (hIn E hy),
          fun j hj ↦ hN E hy _ Sum.inr_ne_inl ((hCircle j).symm ▸ hj)⟩
      exact (prescribed_regular_level_edge_face_incidence d c r hSphere hU f
        (graph.continuous E.1) (graph_edge_lt graph E) hEdge
        (fun y hy ↦ hReg y (hEdge y hy).1 (hEdge y hy).2.1) seed).1 s he
    | inr j =>
      let E : Σ i, Fin (n i) := ⟨.inr j, e⟩
      have hEdge (y : M) (hy : y ∈ periodicGraphOpenEdge γ p E) :
          y ∈ U \ {y | f y = t} ∧ y ∈ coordinateCircleCarrier (d j) (c j) (r j) ∧
            ∀ k, k ≠ j → y ∉ coordinateCircleCarrier (d k) (c k) (r k) := by
        have hyU := hInner _ (hIn E hy)
        exact ⟨⟨hyU, hLNot hyU (fun k ↦ hN E hy _ Sum.inl_ne_inr)⟩, hCircle j ▸ hIn E hy,
          fun k hk hC ↦ hN E hy _ (fun h ↦ hk (Sum.inr.inj h)) ((hCircle k).symm ▸ hC)⟩
      exact (coordinate_circle_edge_face_incidence d c r hr hSphere hU hLClosed j
        (graph.continuous E.1) (graph_edge_lt graph E) hEdge seed).1 s he
  have hRegular (v : M) (i : κ ⊕ ι) (hvi : v ∈ B i)
      (hOnly : ∀ j, j ≠ i → v ∉ B j) : MaterialGraphRegularNeighborhood S (Q i) v := by
    have hU' := hInner i hvi
    have hMake (W : Set M) (hWo : IsOpen W) (hvW : v ∈ W)
        (hNeg : IsConnected (W ∩ Q i false)) (hPos : IsConnected (W ∩ Q i true))
        (hSplit : W ∩ S = (W ∩ Q i false) ∪ (W ∩ Q i true))
        (hWall : W \ S ⊆ closure (W ∩ Q i false) ∩ closure (W ∩ Q i true)) :
        MaterialGraphRegularNeighborhood S (Q i) v := by
      refine ⟨W, hWo, hvW, fun s ↦ ?_⟩
      cases s
      · exact ⟨fun z hz ↦ (show z ∈ W ∩ S from hSplit.symm ▸ Or.inl hz).2,
          hNeg.isPreconnected, fun z hz ↦ (hWall hz).1⟩
      · exact ⟨fun z hz ↦ (show z ∈ W ∩ S from hSplit.symm ▸ Or.inr hz).2,
          hPos.isPreconnected, fun z hz ↦ (hWall hz).2⟩
    cases i with
    | inl k =>
      have hvL := hLevel k hvi
      obtain ⟨e, hvE, hDiff, hNonzero⟩ := hReg v hU' hvL
      obtain ⟨W,hWo,hvW,_,_,_,hNeg,hPos,hSplit,hWall⟩ :=
        exists_two_sided_neighborhood_of_prescribed_regular_level d c r hSphere e hU f hDiff
          ⟨hU',hvE⟩ hvL hNonzero (fun j h ↦ hOnly _ Sum.inr_ne_inl ((hCircle j).symm ▸ h))
      exact hMake W hWo hvW hNeg hPos hSplit hWall
    | inr j =>
      have hvNot := hLNot hU' (fun k ↦ hOnly _ Sum.inl_ne_inr)
      obtain ⟨W,hWo,hvW,_,_,_,hNeg,hPos,hSplit,hWall⟩ :=
        exists_two_sided_neighborhood_of_finite_circle_graph d c r hr hSphere hU hLClosed
          ⟨hU', hvNot⟩ (hCircle j ▸ hvi)
          (fun k hk h ↦ hOnly _ (fun h ↦ hk (Sum.inr.inj h)) ((hCircle k).symm ▸ h))
      exact hMake W hWo hvW hNeg hPos hSplit hWall
  refine exists_materialGraphFaceWalkOrder graph S Q ?_ hTriple hProp hRegular ?_
  · exact fun i ↦ disjoint_left.mpr (fun x hx hxS ↦ hxS.2 (hBsubset i hx))
  · intro v i j hij hi hj h3
    obtain ⟨e, he⟩ := hChart v i j hij hi hj h3
    exact ⟨mixedMaterialLevelCrossing_graphChart d c r hr f t B hCover e he⟩

end MixedGraph

end LeanGeometry.Ilmanen1995
