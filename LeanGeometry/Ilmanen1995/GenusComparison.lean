module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-! # Rank lower bound from paired handle classes

When inclusion preserves the signed intersection numbers of paired handle
classes, their images satisfy a bilinear pairing test for linear independence.
This file proves the pairing test and the resulting rank bound. Applying it to
surfaces requires construction of the intersection pairing, the handle classes,
and the topological identification of the rank with twice the capped genus.
The Euler-defect argument also covers nonorientable pieces when their cut and
glued Euler data obey the boundary and component identities.
-/

namespace LeanGeometry.Ilmanen1995

open scoped BigOperators

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

/-- Two isotropic families with identity cross-pairing form one linearly
independent family. The two coefficient functionals are supplied by pairing
with the first family on the left and with the second family on the right. -/
public theorem linearIndependent_sum_of_bilinear_pairing
    (B : LinearMap.BilinForm K V) (a b : ι → V)
    (haa : ∀ i j, B (a i) (a j) = 0) (hbb : ∀ i j, B (b i) (b j) = 0)
    (hab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0) :
    LinearIndependent K (Sum.elim a b) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro w hsum i
  rw [Fintype.sum_sum_type] at hsum
  cases i with
  | inl i =>
    have hi := congrArg (LinearMap.flip B (b i)) hsum
    simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul, LinearMap.flip_apply,
      Sum.elim_inl, Sum.elim_inr, hab, hbb, mul_zero, Finset.sum_const_zero, add_zero] at hi
    simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] using hi
  | inr i =>
    have hi := congrArg (B (a i)) hsum
    simp only [map_add, map_sum, map_smul, map_zero, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, hab, haa, mul_zero, Finset.sum_const_zero, zero_add] at hi
    simpa only [mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq] using hi

/-- Each pair with the stated intersection matrix contributes two independent
classes to a finite-dimensional target. -/
public theorem twice_card_le_finrank_of_bilinear_pairing [Module.Finite K V]
    (B : LinearMap.BilinForm K V) (a b : ι → V)
    (haa : ∀ i j, B (a i) (a j) = 0) (hbb : ∀ i j, B (b i) (b j) = 0)
    (hab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0) :
    2 * Fintype.card ι ≤ Module.finrank K V := by
  simpa only [Fintype.card_sum, two_mul] using
    (linearIndependent_sum_of_bilinear_pairing B a b haa hbb hab).fintype_card_le_finrank

/-- If an independent calculation identifies the target rank as twice its
handle count, the pairing test bounds the number of input handles. -/
public theorem handle_count_le_of_bilinear_pairing [Module.Finite K V]
    (B : LinearMap.BilinForm K V) {g G : ℕ} (a b : Fin g → V)
    (haa : ∀ i j, B (a i) (a j) = 0) (hbb : ∀ i j, B (b i) (b j) = 0)
    (hab : ∀ i j, B (a i) (b j) = if i = j then 1 else 0)
    (hRank : Module.finrank K V = 2 * G) : g ≤ G := by
  have h := twice_card_le_finrank_of_bilinear_pairing B a b haa hbb hab
  rw [Fintype.card_fin, hRank] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

section Incidence

private theorem card_vertices_le_card_edges_add_card_components {X : Type*} [Finite X]
    (G : SimpleGraph X) :
    Nat.card X ≤ Nat.card G.edgeSet + Nat.card G.ConnectedComponent := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let edge : (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet :=
    fun p ↦ p.1.toSimpleGraph_hom.mapEdgeSet p.2
  have he : Function.Injective edge := by
    rintro ⟨c, e⟩ ⟨d, f⟩ hef
    have heq : Sym2.map (Subtype.val : c → X) e.val = Sym2.map (Subtype.val : d → X) f.val :=
      congrArg Subtype.val hef
    let x := e.val.out.1
    have hx : x.val ∈ Sym2.map (Subtype.val : d → X) f.val := by
      rw [← heq]
      exact Sym2.mem_map.mpr ⟨x, Sym2.out_fst_mem e.val, rfl⟩
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hx
    have hcd : c = d := SimpleGraph.ConnectedComponent.eq_of_common_vertex x.property
      (hy ▸ y.property)
    subst d
    have hef' : e = f := Subtype.ext ((Sym2.map.injective Subtype.val_injective) heq)
    rw [hef']
  have heCard : (∑ c : G.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet) ≤ Nat.card G.edgeSet := by
    rw [← Nat.card_sigma]
    exact Nat.card_le_card_of_injective edge he
  have hvCard : (∑ c : G.ConnectedComponent, Nat.card c) = Nat.card X := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G.ConnectedComponent))
    (fun c _ ↦ c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one)
  rw [hvCard, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rw [Nat.card_eq_fintype_card (α := G.ConnectedComponent)]
  exact hsum.trans (Nat.add_le_add_right heCard _)

/-- The bipartite graph of a gluing, identifying components joined by at
least one boundary circle. Parallel circles yield the same simple edge. -/
@[expose] public def boundaryIncidenceGraph {L R S : Type*} (l : S → L) (r : S → R) :
    SimpleGraph (L ⊕ R) :=
  SimpleGraph.fromRel (fun x y ↦ ∃ e, x = Sum.inl (l e) ∧ y = Sum.inr (r e))

/-- Each boundary circle can reduce the component count by at most one. This
includes repeated incidences and isolated components. -/
public theorem left_right_card_le_gluing_card_add_components
    {L R S : Type*} [Finite L] [Finite R] [Finite S] (l : S → L) (r : S → R) :
    Nat.card L + Nat.card R ≤
      Nat.card S + Nat.card (boundaryIncidenceGraph l r).ConnectedComponent := by
  let G := boundaryIncidenceGraph l r
  let edge : S → G.edgeSet := fun e ↦
    ⟨s(Sum.inl (l e), Sum.inr (r e)), G.mem_edgeSet.mpr
      ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨by simp, Or.inl ⟨e, rfl, rfl⟩⟩)⟩
  have hedge : Function.Surjective edge := by
    intro a
    obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective a.val
    change s(x, y) = a.val at hxy
    have hadj : G.Adj x y := by
      apply G.mem_edgeSet.mp
      rw [hxy]
      exact a.property
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact ⟨e, Subtype.ext hxy⟩
    · exact ⟨e, Subtype.ext (Sym2.eq_swap.trans hxy)⟩
  rw [← Nat.card_sum]
  exact (card_vertices_le_card_edges_add_card_components G).trans
    (Nat.add_le_add_right (Nat.card_le_card_of_surjective edge hedge) _)

/-- Half the Euler characteristic defect after capping the boundary. The
rational value admits a half-integer for a nonorientable capped surface. -/
@[expose] public def cappedGenusDefect (components boundary : ℕ) (euler : ℤ) : ℚ :=
  (2 * (components : ℚ) - (boundary : ℚ) - (euler : ℚ)) / 2

/-- For numbers satisfying the gluing equations, the excess defect after
gluing equals the edge excess of the incidence multigraph. -/
public theorem cappedGenusDefect_euler_gluing
    {L R S : Type*} [Finite L] [Finite R] [Finite S] (l : S → L) (r : S → R)
    {bL bR bQ : ℕ} {χL χR χQ : ℤ}
    (hEuler : χQ = χL + χR) (hBoundary : bQ + 2 * Nat.card S = bL + bR) :
    cappedGenusDefect (Nat.card (boundaryIncidenceGraph l r).ConnectedComponent) bQ χQ =
      cappedGenusDefect (Nat.card L) bL χL + cappedGenusDefect (Nat.card R) bR χR +
        ((Nat.card S : ℚ) + Nat.card (boundaryIncidenceGraph l r).ConnectedComponent -
          Nat.card L - Nat.card R) := by
  have hBoundary' : (bQ : ℚ) + 2 * Nat.card S = (bL : ℚ) + bR := by exact_mod_cast hBoundary
  have hEuler' : (χQ : ℚ) = (χL : ℚ) + χR := by exact_mod_cast hEuler
  unfold cappedGenusDefect
  linarith

/-- Euler additivity and the boundary-circle count give monotonicity of the
capped defect once topology supplies the incidence description of the glued
components and the nonnegative defect of the complementary piece. -/
public theorem cappedGenusDefect_le_of_euler_gluing
    {L R S : Type*} [Finite L] [Finite R] [Finite S] (l : S → L) (r : S → R)
    {bL bR bQ : ℕ} {χL χR χQ : ℤ}
    (hEuler : χQ = χL + χR) (hBoundary : bQ + 2 * Nat.card S = bL + bR)
    (hComplement : 0 ≤ cappedGenusDefect (Nat.card R) bR χR) :
    cappedGenusDefect (Nat.card L) bL χL ≤
      cappedGenusDefect (Nat.card (boundaryIncidenceGraph l r).ConnectedComponent) bQ χQ := by
  have hGraph := left_right_card_le_gluing_card_add_components l r
  have hGraph' : (Nat.card L : ℚ) + Nat.card R ≤
      Nat.card S + Nat.card (boundaryIncidenceGraph l r).ConnectedComponent := by exact_mod_cast hGraph
  rw [cappedGenusDefect_euler_gluing l r hEuler hBoundary]
  linarith

end Incidence

end LeanGeometry.Ilmanen1995
