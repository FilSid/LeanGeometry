module

public import LeanGeometry.Ilmanen1995.GenusComparison
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Sym.Sym2
import LeanGeometry.Ilmanen1995.GaussBonnetAssembly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Euler counts for finite triangulated caps

For each boundary circle, capping adds a tip, one radial edge to each boundary
vertex, and one triangle over each boundary edge. This file records those
incidences and proves the Euler counts. Realizing the data by cone disks,
identifying their boundary circles in the surface, and identifying the count
with the topological Euler characteristic require separate arguments.
-/

namespace LeanGeometry.Ilmanen1995

open scoped BigOperators

/-- The signed Euler count of three finite cell index types. -/
@[expose] public def triangulationEuler (V E F : Type*) [Fintype V] [Fintype E] [Fintype F] : ℤ :=
  (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F

section Incidence

variable {V E C : Type*} {BV BE : C → Type*}

/-- Old edges retain their endpoints, and each new radial edge joins the tip
of its cap to the corresponding old boundary vertex. -/
@[expose] public def cappedEdgeEndpoints (vertexIn : ∀ c, BV c ↪ V)
    (oldTail oldHead : E → V) : (E ⊕ Sigma BV) → (V ⊕ C) × (V ⊕ C)
  | Sum.inl e => (Sum.inl (oldTail e), Sum.inl (oldHead e))
  | Sum.inr ⟨c, v⟩ => (Sum.inr c, Sum.inl (vertexIn c v))

/-- The triangle above an old boundary edge has the cap tip and the two old
endpoints as vertices. -/
@[expose] public def coneTriangleVertices (vertexIn : ∀ c, BV c ↪ V)
    (tail head : ∀ c, BE c → BV c) (c : C) (e : BE c) : Fin 3 → V ⊕ C :=
  ![Sum.inr c, Sum.inl (vertexIn c (tail c e)), Sum.inl (vertexIn c (head c e))]

/-- The three edges of the new triangle are the two radial edges and the
old boundary edge. Their cyclic order starts with the radial edge at the tail. -/
@[expose] public def coneTriangleEdges (edgeIn : ∀ c, BE c ↪ E)
    (tail head : ∀ c, BE c → BV c) (c : C) (e : BE c) : Fin 3 → E ⊕ Sigma BV :=
  ![Sum.inr ⟨c, tail c e⟩, Sum.inl (edgeIn c e), Sum.inr ⟨c, head c e⟩]

/-- If the base edge has distinct endpoints, the new cone triangle has
three distinct vertices. -/
public theorem coneTriangleVertices_injective (vertexIn : ∀ c, BV c ↪ V)
    (tail head : ∀ c, BE c → BV c) (c : C) (e : BE c) (hne : tail c e ≠ head c e) :
    Function.Injective (coneTriangleVertices vertexIn tail head c e) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [coneTriangleVertices]

/-- Each side in the cone triangle joins the corresponding cyclic pair
of vertices, accounting for the reversed final radial edge. -/
public theorem coneTriangleEdge_endpoints_match (vertexIn : ∀ c, BV c ↪ V)
    (edgeIn : ∀ c, BE c ↪ E) (oldTail oldHead : E → V)
    (tail head : ∀ c, BE c → BV c) (c : C) (e : BE c)
    (hTail : oldTail (edgeIn c e) = vertexIn c (tail c e))
    (hHead : oldHead (edgeIn c e) = vertexIn c (head c e)) (j : Fin 3) :
    let p := cappedEdgeEndpoints vertexIn oldTail oldHead (coneTriangleEdges edgeIn tail head c e j)
    s(p.1, p.2) = s(coneTriangleVertices vertexIn tail head c e j,
      coneTriangleVertices vertexIn tail head c e (j + 1)) := by
  dsimp only
  fin_cases j
  · rfl
  · simp [cappedEdgeEndpoints, coneTriangleEdges, coneTriangleVertices, hTail, hHead]
  · exact Sym2.eq_swap

end Incidence

/-- Every component with one outgoing edge per vertex contributes one to
the Euler count when capped. Distinct caps use distinct tips, radial edges
and triangles, regardless of which components of the original surface they meet. -/
public theorem triangulationEuler_add_boundary_cones
    (V E F C : Type*) [Fintype V] [Fintype E] [Fintype F] [Fintype C]
    (BV BE : C → Type*) [∀ c, Fintype (BV c)] [∀ c, Fintype (BE c)]
    (tail : ∀ c, BE c → BV c) (hTail : ∀ c (v : BV c), ∃! e, tail c e = v) :
    triangulationEuler (V ⊕ C) (E ⊕ Sigma BV) (F ⊕ Sigma BE) =
      triangulationEuler V E F + Fintype.card C := by
  have hRadial : Fintype.card (Sigma BE) = Fintype.card (Sigma BV) := by
    simp only [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ ↦ boundary_edges_card_eq_vertices (tail c) (hTail c)
  simp only [triangulationEuler, Fintype.card_sum, hRadial, Nat.cast_add]
  omega

/-- The Euler defect written in terms of the open triangulation agrees with
the defect of the capped triangulation, using the same component count. -/
public theorem cappedGenusDefect_eq_sub_half_triangulationEuler_of_caps
    (V E F C : Type*) [Fintype V] [Fintype E] [Fintype F] [Fintype C]
    (BV BE : C → Type*) [∀ c, Fintype (BV c)] [∀ c, Fintype (BE c)]
    (tail : ∀ c, BE c → BV c) (hTail : ∀ c (v : BV c), ∃! e, tail c e = v)
    (components : ℕ) :
    cappedGenusDefect components (Fintype.card C) (triangulationEuler V E F) =
      (components : ℚ) -
        (triangulationEuler (V ⊕ C) (E ⊕ Sigma BV) (F ⊕ Sigma BE) : ℚ) / 2 := by
  rw [triangulationEuler_add_boundary_cones V E F C BV BE tail hTail]
  push_cast
  unfold cappedGenusDefect
  ring

/-- Gluing along a cyclic boundary identifies vertices and edges exactly
once, while all faces remain. The boundary has equal vertex and edge counts,
so the Euler counts of the two pieces add. -/
public theorem triangulationEuler_glue_boundary
    (VL VR EL ER FL FR BV BE : Type*)
    [Fintype VL] [Fintype VR] [Fintype EL] [Fintype ER]
    [Fintype FL] [Fintype FR] [Fintype BV] [Fintype BE]
    (tail : BE → BV) (hTail : ∀ v, ∃! e, tail e = v) :
    triangulationEuler ((VL ⊕ VR) ⊕ BV) ((EL ⊕ ER) ⊕ BE) (FL ⊕ FR) =
      triangulationEuler (VL ⊕ BV) (EL ⊕ BE) FL + triangulationEuler (VR ⊕ BV) (ER ⊕ BE) FR := by
  simp only [triangulationEuler, Fintype.card_sum, boundary_edges_card_eq_vertices tail hTail,
    Nat.cast_add]
  omega

end LeanGeometry.Ilmanen1995
