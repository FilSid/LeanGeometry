module

public import LeanGeometry.Ilmanen1995.CapEuler
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Mod-two incidence and the Euler bound of a closed triangulation

The kernel of the edge difference map consists of functions constant on each
component of its incidence graph. For the dual graph of a triangulation this
is the kernel of the top-dimensional boundary map over `ZMod 2`.
-/

namespace LeanGeometry.Ilmanen1995

open scoped BigOperators Matrix

/-- The graph associated to a list of pairs of endpoints. Parallel edges
have the same adjacency, which does not change connected components. -/
@[expose] public def endpointGraph {E V : Type*} (tail head : E → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w ↦ ∃ e, tail e = v ∧ head e = w

/-- The difference between the values at the two endpoints of each edge. -/
@[expose] public def endpointDifference {K E V : Type*} [Field K] (tail head : E → V) :
    (V → K) →ₗ[K] (E → K) where
  toFun f e := f (head e) - f (tail e)
  map_add' f g := by ext e; simp; ring
  map_smul' c f := by ext e; simp [mul_sub]

/-- The kernel of edge differencing consists exactly of functions pulled
back from the component quotient. -/
public noncomputable def endpointDifferenceKerEquiv {K E V : Type*} [Field K]
    (tail head : E → V) :
    (LinearMap.ker (endpointDifference (K := K) tail head)) ≃ₗ[K]
      ((endpointGraph tail head).ConnectedComponent → K) := by
  let G := endpointGraph tail head
  let q := G.connectedComponentMk
  have hEnds (e : E) : q (tail e) = q (head e) := by
    by_cases he : tail e = head e
    · exact congrArg q he
    · have h : G.Adj (tail e) (head e) := (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨he, Or.inl ⟨e, rfl, rfl⟩⟩
      exact SimpleGraph.ConnectedComponent.sound h.reachable
  let lift : (G.ConnectedComponent → K) →ₗ[K] LinearMap.ker (endpointDifference tail head) :=
    { toFun := fun g ↦ ⟨g ∘ q, LinearMap.mem_ker.mpr (by
        ext e
        change g (q (head e)) - g (q (tail e)) = 0
        rw [hEnds, sub_self])⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine (LinearEquiv.ofBijective lift ⟨?_, ?_⟩).symm
  · intro g h heq
    funext c
    refine SimpleGraph.ConnectedComponent.ind (fun v ↦ ?_) c
    exact congrFun (congrArg Subtype.val heq) v
  · intro f
    have hEdge (e : E) : f.val (head e) = f.val (tail e) :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp f.property) e)
    have hAdj {v w : V} (h : G.Adj v w) : f.val v = f.val w := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact (hEdge e).symm
      · exact hEdge e
    have hReach (v w : V) (h : G.Reachable v w) : f.val v = f.val w := by
      obtain ⟨walk⟩ := h
      induction walk with
      | nil => rfl
      | cons h _ ih => exact (hAdj h).trans ih
    exact ⟨Quot.lift f.val hReach, Subtype.ext rfl⟩

/-- Each component contributes exactly one kernel dimension. -/
public theorem finrank_ker_endpointDifference {K E V : Type*} [Field K]
    [Fintype V] (tail head : E → V) :
    Module.finrank K (LinearMap.ker (endpointDifference (K := K) tail head)) =
      Nat.card (endpointGraph tail head).ConnectedComponent := by
  classical
  let := Fintype.ofFinite (endpointGraph tail head).ConnectedComponent
  rw [(endpointDifferenceKerEquiv (K := K) tail head).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Endpoint differences have rank the number of vertices minus components. -/
public theorem finrank_range_endpointDifference_add_card_components {K E V : Type*} [Field K]
    [Fintype V] (tail head : E → V) :
    Module.finrank K (LinearMap.range (endpointDifference (K := K) tail head)) +
      Nat.card (endpointGraph tail head).ConnectedComponent = Fintype.card V := by
  simpa only [finrank_ker_endpointDifference, Module.finrank_fintype_fun_eq_card] using
    (endpointDifference (K := K) tail head).finrank_range_add_finrank_ker

/-- The mod-two sum of an edge cochain on the three sides of each triangle. -/
@[expose] public def triangleEdgeSum {E T : Type*} (side : T → Fin 3 → E) :
    (E → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) where
  toFun f t := ∑ i, f (side t i)
  map_add' f g := by ext t; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext t; simp [Finset.mul_sum]

/-- The transpose of triangle coboundary is the dual-graph difference map
when every edge is incident to exactly its two named distinct faces. -/
public theorem triangleEdgeSum_transpose_eq_endpointDifference
    {E T : Type*} [Fintype E] [Fintype T] [DecidableEq E] [DecidableEq T]
    (side : T → Fin 3 → E) (face₀ face₁ : E → T)
    (hSides : ∀ t, Function.Injective (side t)) (hFaces : ∀ e, face₀ e ≠ face₁ e)
    (hIncidence : ∀ t e, (∃ i, side t i = e) ↔ t = face₀ e ∨ t = face₁ e) :
    (LinearMap.toMatrix' (triangleEdgeSum side))ᵀ =
      LinearMap.toMatrix' (endpointDifference (K := ZMod 2) face₀ face₁) := by
  ext e t
  simp only [Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  change (∑ i, (Pi.single (M := fun _ : E ↦ ZMod 2) e 1) (side t i)) =
    (Pi.single (M := fun _ : T ↦ ZMod 2) t 1) (face₁ e) -
      (Pi.single (M := fun _ : T ↦ ZMod 2) t 1) (face₀ e)
  simp only [Pi.single_apply, ZModModule.sub_eq_add]
  by_cases he : ∃ i, side t i = e
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi]
      rcases (hIncidence t e).mp ⟨i, hi⟩ with ht | ht
      · simp [ht, Ne.symm (hFaces e)]
      · simp [ht, hFaces e]
    · intro j _ hji
      exact ite_eq_right (fun heq ↦ hji (hSides t (heq.trans hi.symm)))
    · simp
  · have hf : ¬ (t = face₀ e ∨ t = face₁ e) := mt (hIncidence t e).mpr he
    simp only [not_or] at hf
    rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ he ⟨i, h⟩)]
    simp [Ne.symm hf.1, Ne.symm hf.2]

/-- The triangle edge sum annihilates the differences of a vertex cochain.
The order of the endpoints on a side is immaterial in characteristic two. -/
public theorem triangleEdgeSum_comp_endpointDifference_eq_zero
    {V E T : Type*} (tail head : E → V) (vertex : T → Fin 3 → V) (side : T → Fin 3 → E)
    (hEndpoints : ∀ t i,
      (tail (side t i) = vertex t i ∧ head (side t i) = vertex t (i + 1)) ∨
      (tail (side t i) = vertex t (i + 1) ∧ head (side t i) = vertex t i)) :
    (triangleEdgeSum side).comp (endpointDifference tail head) = 0 := by
  ext f t
  change (∑ i, (f (head (side t i)) - f (tail (side t i)))) = 0
  have h (i) : f (head (side t i)) - f (tail (side t i)) =
      f (vertex t (i + 1)) - f (vertex t i) := by
    rcases hEndpoints t i with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]
    · rw [ht, hh, ZModModule.sub_eq_add, ZModModule.sub_eq_add, add_comm]
  simp_rw [h]
  rw [Fin.sum_univ_three]
  change (f (vertex t 1) - f (vertex t 0)) + (f (vertex t 2) - f (vertex t 1)) +
    (f (vertex t 0) - f (vertex t 2)) = 0
  ring

private theorem rank_toMatrix'_eq_finrank_range {K E T : Type*} [Field K]
    [Fintype E] [DecidableEq E] (f : (E → K) →ₗ[K] T → K) :
    (LinearMap.toMatrix' f).rank = Module.finrank K (LinearMap.range f) := by
  have h : (LinearMap.toMatrix' f).mulVecLin = f := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec f x
  rw [Matrix.rank, h]

/-- Rank–nullity and the containment of the first coboundary image in the
second coboundary kernel bound the Euler count by the sum of the primal
and dual component counts, with no orientability assumption. -/
public theorem triangulationEuler_le_card_primal_add_card_dual
    {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    (tail head : E → V) (vertex : T → Fin 3 → V) (side : T → Fin 3 → E)
    (face₀ face₁ : E → T)
    (hEndpoints : ∀ t i,
      (tail (side t i) = vertex t i ∧ head (side t i) = vertex t (i + 1)) ∨
      (tail (side t i) = vertex t (i + 1) ∧ head (side t i) = vertex t i))
    (hSides : ∀ t, Function.Injective (side t)) (hFaces : ∀ e, face₀ e ≠ face₁ e)
    (hIncidence : ∀ t e, (∃ i, side t i = e) ↔ t = face₀ e ∨ t = face₁ e) :
    triangulationEuler V E T ≤ (Nat.card (endpointGraph tail head).ConnectedComponent : ℤ) +
      Nat.card (endpointGraph face₀ face₁).ConnectedComponent := by
  classical
  have hRank : Module.finrank (ZMod 2) (LinearMap.range (triangleEdgeSum side)) =
      Module.finrank (ZMod 2) (LinearMap.range (endpointDifference (K := ZMod 2) face₀ face₁)) := by
    rw [← rank_toMatrix'_eq_finrank_range, ← rank_toMatrix'_eq_finrank_range,
      ← triangleEdgeSum_transpose_eq_endpointDifference side face₀ face₁ hSides hFaces hIncidence,
      Matrix.rank_transpose]
  have hContain := (LinearMap.range_le_ker_iff.mpr
    (triangleEdgeSum_comp_endpointDifference_eq_zero tail head vertex side hEndpoints))
  have hRankLe := Submodule.finrank_mono hContain
  have hRankNullity := (triangleEdgeSum side).finrank_range_add_finrank_ker
  rw [hRank, Module.finrank_fintype_fun_eq_card] at hRankNullity
  have hPrimal := finrank_range_endpointDifference_add_card_components (K := ZMod 2) tail head
  have hDual := finrank_range_endpointDifference_add_card_components (K := ZMod 2) face₀ face₁
  unfold triangulationEuler
  omega

/-- When all vertices belong to faces and all faces incident to a vertex are
connected in the dual graph, choosing an incident face at each vertex induces
a surjection from primal to dual components. -/
public theorem card_dual_components_le_card_primal_of_vertex_star_connected
    {V E T : Type*} [Finite V] [Finite T]
    (tail head : E → V) (vertex : T → Fin 3 → V) (side : T → Fin 3 → E)
    (face₀ face₁ : E → T)
    (hEndpoints : ∀ t i,
      (tail (side t i) = vertex t i ∧ head (side t i) = vertex t (i + 1)) ∨
      (tail (side t i) = vertex t (i + 1) ∧ head (side t i) = vertex t i))
    (hEdgeFace : ∀ e, ∃ t i, side t i = e)
    (hVertexFace : ∀ v, ∃ t i, vertex t i = v)
    (hStar : ∀ t u i j, vertex t i = vertex u j → (endpointGraph face₀ face₁).Reachable t u) :
    Nat.card (endpointGraph face₀ face₁).ConnectedComponent ≤
      Nat.card (endpointGraph tail head).ConnectedComponent := by
  classical
  let P := endpointGraph tail head
  let D := endpointGraph face₀ face₁
  choose face index hIndex using hVertexFace
  have hThrough (v : V) (t : T) (i : Fin 3) (hv : vertex t i = v) : D.Reachable (face v) t :=
    hStar (face v) t (index v) i ((hIndex v).trans hv.symm)
  have hEdge (e : E) : D.Reachable (face (tail e)) (face (head e)) := by
    obtain ⟨t, i, rfl⟩ := hEdgeFace e
    rcases hEndpoints t i with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact (hThrough _ t i ht.symm).trans (hThrough _ t (i + 1) hh.symm).symm
    · exact (hThrough _ t (i + 1) ht.symm).trans (hThrough _ t i hh.symm).symm
  have hAdj {v w : V} (h : P.Adj v w) : D.Reachable (face v) (face w) := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact hEdge e
    · exact (hEdge e).symm
  have hReach (v w : V) (h : P.Reachable v w) : D.Reachable (face v) (face w) := by
    obtain ⟨walk⟩ := h
    induction walk with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (hAdj h).trans ih
  let f : P.ConnectedComponent → D.ConnectedComponent :=
    Quot.lift (fun v ↦ D.connectedComponentMk (face v))
      (fun v w h ↦ SimpleGraph.ConnectedComponent.sound (hReach v w h))
  apply Nat.card_le_card_of_surjective f
  intro d
  refine SimpleGraph.ConnectedComponent.ind (fun t ↦ ?_) d
  exact ⟨P.connectedComponentMk (vertex t 0), SimpleGraph.ConnectedComponent.sound (hThrough _ t 0 rfl)⟩

/-- A closed triangulation with dual-connected vertex stars has nonnegative
capped Euler defect with respect to the primal component count. -/
public theorem cappedGenusDefect_nonneg_of_closed_triangulation
    {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    (tail head : E → V) (vertex : T → Fin 3 → V) (side : T → Fin 3 → E)
    (face₀ face₁ : E → T)
    (hEndpoints : ∀ t i,
      (tail (side t i) = vertex t i ∧ head (side t i) = vertex t (i + 1)) ∨
      (tail (side t i) = vertex t (i + 1) ∧ head (side t i) = vertex t i))
    (hSides : ∀ t, Function.Injective (side t)) (hFaces : ∀ e, face₀ e ≠ face₁ e)
    (hIncidence : ∀ t e, (∃ i, side t i = e) ↔ t = face₀ e ∨ t = face₁ e)
    (hVertexFace : ∀ v, ∃ t i, vertex t i = v)
    (hStar : ∀ t u i j, vertex t i = vertex u j → (endpointGraph face₀ face₁).Reachable t u) :
    0 ≤ cappedGenusDefect (Nat.card (endpointGraph tail head).ConnectedComponent) 0
      (triangulationEuler V E T) := by
  have h := triangulationEuler_le_card_primal_add_card_dual
    tail head vertex side face₀ face₁ hEndpoints hSides hFaces hIncidence
  have hCount := card_dual_components_le_card_primal_of_vertex_star_connected
    tail head vertex side face₀ face₁ hEndpoints
    (fun e ↦ ⟨face₀ e, (hIncidence (face₀ e) e).mpr (Or.inl rfl)⟩) hVertexFace hStar
  have hc : (Nat.card (endpointGraph face₀ face₁).ConnectedComponent : ℤ) ≤
      Nat.card (endpointGraph tail head).ConnectedComponent := by exact_mod_cast hCount
  have hz : triangulationEuler V E T ≤
      (Nat.card (endpointGraph tail head).ConnectedComponent : ℤ) +
        Nat.card (endpointGraph tail head).ConnectedComponent := by omega
  have h' : (triangulationEuler V E T : ℚ) ≤
      (Nat.card (endpointGraph tail head).ConnectedComponent : ℚ) +
        Nat.card (endpointGraph tail head).ConnectedComponent := by
    exact_mod_cast hz
  unfold cappedGenusDefect
  linarith

end LeanGeometry.Ilmanen1995
