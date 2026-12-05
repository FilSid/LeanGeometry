module

public import LeanGeometry.Ilmanen1995.TriangleFlagComplex
public import LeanGeometry.Ilmanen1995.TriangleReferenceStrata
import Mathlib.Tactic.FinCases

/-! # Incidence flags from actual closed material triangle sides -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped unitInterval

local notation "Δ" => standardCoordinateTriangle

/-- Reference triangle vertices, read inside the actual closed triangle. -/
@[expose] public def materialReferenceTriangleVertex (j : Fin 3) : Δ :=
  ⟨referenceTriangleCorner j,by fin_cases j <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]⟩

/-- Its initial side endpoint is the corresponding vertex. -/
public theorem closedCoordinateTriangleSide_start (j : Fin 3) :
    closedCoordinateTriangleSide j 0 = materialReferenceTriangleVertex j := by
  exact Subtype.ext (coordinateTriangleEdge_end_zero j)

/-- Its terminal side endpoint is the next vertex in the reference cycle. -/
public theorem closedCoordinateTriangleSide_finish (j : Fin 3) :
    closedCoordinateTriangleSide j 1 = materialReferenceTriangleVertex (finRotate 3 j) := by
  have hj := (show ∀ i : Fin 3, finRotate 3 i = i+1 by decide) j
  exact Subtype.ext ((coordinateTriangleEdge_end_one j).trans (congrArg referenceTriangleCorner hj.symm))

private theorem referenceVertex_injective : Injective materialReferenceTriangleVertex := by
  intro i j h
  have h' := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [materialReferenceTriangleVertex,referenceTriangleCorner] at h'

private noncomputable def sideMidpoint : I := ⟨1/2,by constructor <;> norm_num⟩

private theorem refSideMidpoint_injective :
    Injective (fun j ↦ closedCoordinateTriangleSide j sideMidpoint) := by
  intro i j h
  have h' := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [closedCoordinateTriangleSide,coordinateTriangleEdge,sideMidpoint] at h'

private theorem shoreParameter_midpoint (b : Bool) :
    shoreParameter b sideMidpoint = sideMidpoint := by
  cases b
  · rfl
  · apply Subtype.ext
    norm_num [shoreParameter,sideMidpoint,unitInterval.coe_symm_eq]

/-- Forget the bank rank of a triangle side, preserving its physical
edge label and its interior or exterior status. -/
@[expose] public def physicalTriangleEdgeLabel {T EI EB : Type*}
    (s : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) (c : T × Fin 3) : EI ⊕ EB :=
  (s c).map Prod.fst id

/-- The rank-zero bank represents each interior curve; the exterior
curve has precisely one incident triangle side. -/
@[expose] public def physicalTriangleEdgeRepresentative {T EI EB : Type*}
    (s : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) : EI ⊕ EB → T × Fin 3
  | .inl e => s.symm (.inl (e,0))
  | .inr e => s.symm (.inr e)

private theorem physicalLabel_rep {T EI EB : Type*}
    (s : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB) (e : EI ⊕ EB) :
    physicalTriangleEdgeLabel s (physicalTriangleEdgeRepresentative s e) = e := by
  cases e <;> simp [physicalTriangleEdgeLabel,physicalTriangleEdgeRepresentative]

/-- Every side is the canonical representative of its physical edge,
with the actual same or reflected parameter. This determines the
orientation used when passing to the geometric flag complex. -/
public theorem triangleSide_eq_physicalRepresentative {M T EI EB : Type*}
    (Q : T → Δ → M) (s : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (hPair : ∀ e : EI, ∃ rev : Bool, ∀ u : I,
      let p := s.symm (.inl (e,0))
      let q := s.symm (.inl (e,1))
      Q p.1 (closedCoordinateTriangleSide p.2 u) =
        Q q.1 (closedCoordinateTriangleSide q.2 (shoreParameter rev u)))
    (c : T × Fin 3) :
    let rep := physicalTriangleEdgeRepresentative s (physicalTriangleEdgeLabel s c)
    ∃ b : Bool, ∀ u : I, Q c.1 (closedCoordinateTriangleSide c.2 u) =
      Q rep.1 (closedCoordinateTriangleSide rep.2 (shoreParameter b u)) := by
  let edge (c : T × Fin 3) := physicalTriangleEdgeLabel s c
  let rep := physicalTriangleEdgeRepresentative s
  let path (c : T × Fin 3) (u : I) := Q c.1 (closedCoordinateTriangleSide c.2 u)
  change ∃ b : Bool, ∀ u : I, path c u = path (rep (edge c)) (shoreParameter b u)
  cases hs : s c with
  | inl e =>
    obtain ⟨e,j⟩ := e
    have hc : edge c = .inl e := by simp [edge,physicalTriangleEdgeLabel,hs]
    rw [hc]
    fin_cases j
    · change s c = .inl (e,(0 : Fin 2)) at hs
      have he : rep (.inl e) = c := by
        change s.symm (.inl (e,0)) = c
        rw [← hs,s.symm_apply_apply]
      exact ⟨false,fun u ↦ by rw [he]; rfl⟩
    · change s c = .inl (e,(1 : Fin 2)) at hs
      obtain ⟨b,hb⟩ := hPair e
      have he : s.symm (.inl (e,1)) = c := by rw [← hs,s.symm_apply_apply]
      refine ⟨b,fun u ↦ ?_⟩
      have h := hb (shoreParameter b u)
      change path (rep (.inl e)) (shoreParameter b u) =
        path (s.symm (.inl (e,1))) (shoreParameter b (shoreParameter b u)) at h
      rw [he,shoreParameter_involutive] at h
      exact h.symm
  | inr e =>
    have hc : edge c = .inr e := by simp [edge,physicalTriangleEdgeLabel,hs]
    have he : rep (.inr e) = c := by
      change s.symm (.inr e) = c
      rw [← hs,s.symm_apply_apply]
    exact ⟨false,fun u ↦ by rw [hc,he]; rfl⟩

/-- Construct the full finite-incidence data from the actual injective
triangle charts and true paired sides. In particular, two distinct
geometric sides of one triangle cannot share a physical edge label:
their midpoints would coincide in the material chart. -/
public theorem exists_materialTriangleFlagIncidence {M V T EI EB : Type*}
    (Q : T → Δ → M) (hInj : ∀ t, Injective (Q t))
    (s : T × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (hPair : ∀ e : EI, ∃ rev : Bool, ∀ u : I,
      let p := s.symm (.inl (e,0))
      let q := s.symm (.inl (e,1))
      Q p.1 (closedCoordinateTriangleSide p.2 u) =
        Q q.1 (closedCoordinateTriangleSide q.2 (shoreParameter rev u)))
    (vertex : T → Fin 3 → V) (read : V → M) (hRead : Injective read)
    (hV : Surjective (fun c : T × Fin 3 ↦ vertex c.1 c.2))
    (hVertex : ∀ t j, read (vertex t j) = Q t (materialReferenceTriangleVertex j)) :
    ∃ C : TriangleFlagIncidence V (EI ⊕ EB) T,
      (∀ t j, C.vertex t j = vertex t j) ∧
      (∀ t j, C.edge t j = physicalTriangleEdgeLabel s (t,j)) ∧
      ∀ e b, let p := physicalTriangleEdgeRepresentative s e
        read (C.endpoint e b) = Q p.1 (closedCoordinateTriangleSide p.2 (if b then 1 else 0)) := by
  let edge (c : T × Fin 3) := physicalTriangleEdgeLabel s c
  let rep := physicalTriangleEdgeRepresentative s
  let path (c : T × Fin 3) (u : I) := Q c.1 (closedCoordinateTriangleSide c.2 u)
  have hStart (c : T × Fin 3) : path c 0 = read (vertex c.1 c.2) := by
    rw [hVertex,← closedCoordinateTriangleSide_start]
  have hFinish (c : T × Fin 3) : path c 1 = read (vertex c.1 (finRotate 3 c.2)) := by
    rw [hVertex,← closedCoordinateTriangleSide_finish]
  have hPath (c : T × Fin 3) :=
    triangleSide_eq_physicalRepresentative Q s hPair c
  let endpoint (e : EI ⊕ EB) (b : Bool) :=
    vertex (rep e).1 (if b then finRotate 3 (rep e).2 else (rep e).2)
  have hEndpoint (e : EI ⊕ EB) (b : Bool) :
      read (endpoint e b) = path (rep e) (if b then 1 else 0) := by
    cases b
    · exact (hStart (rep e)).symm
    · exact (hFinish (rep e)).symm
  have hvInj (t : T) : Injective (vertex t) := by
    intro i j h
    apply referenceVertex_injective (hInj t ?_)
    rw [← hVertex,← hVertex,h]
  have heInj (t : T) : Injective (fun j ↦ edge (t,j)) := by
    intro i j he
    change edge (t,i) = edge (t,j) at he
    obtain ⟨a,ha⟩ := hPath (t,i)
    obtain ⟨b,hb⟩ := hPath (t,j)
    have hI : path (t,i) sideMidpoint = path (rep (edge (t,i))) (shoreParameter a sideMidpoint) :=
      ha sideMidpoint
    have hJ : path (t,j) sideMidpoint = path (rep (edge (t,j))) (shoreParameter b sideMidpoint) :=
      hb sideMidpoint
    rw [shoreParameter_midpoint, he] at hI
    rw [shoreParameter_midpoint] at hJ
    exact refSideMidpoint_injective (hInj t (hI.trans hJ.symm))
  have hEndInj (e : EI ⊕ EB) : Injective (endpoint e) := by
    intro a b hab
    have hu := hvInj (rep e).1 hab
    have hne : (rep e).2 ≠ finRotate 3 (rep e).2 :=
      (show ∀ i : Fin 3, i ≠ finRotate 3 i by decide) _
    change (if a then finRotate 3 (rep e).2 else (rep e).2) =
      (if b then finRotate 3 (rep e).2 else (rep e).2) at hu
    cases a <;> cases b <;> simp_all
  have hEnd (t : T) (j : Fin 3) :
      ({vertex t j,vertex t (finRotate 3 j)} : Set V) =
        {endpoint (edge (t,j)) false,endpoint (edge (t,j)) true} := by
    obtain ⟨b,hb⟩ := hPath (t,j)
    have h0 : path (t,j) 0 = path (rep (edge (t,j))) (shoreParameter b 0) := hb 0
    have h1 : path (t,j) 1 = path (rep (edge (t,j))) (shoreParameter b 1) := hb 1
    rw [hStart] at h0
    rw [hFinish] at h1
    cases b
    · have h0' := hRead (h0.trans (hEndpoint (edge (t,j)) false).symm)
      have h1' := hRead (h1.trans (hEndpoint (edge (t,j)) true).symm)
      rw [h0',h1']
    · simp only [shoreParameter, ↓reduceIte, unitInterval.symm_zero, unitInterval.symm_one] at h0 h1
      have h0' := hRead (h0.trans (hEndpoint (edge (t,j)) true).symm)
      have h1' := hRead (h1.trans (hEndpoint (edge (t,j)) false).symm)
      rw [h0',h1',pair_comm]
  refine ⟨⟨vertex,(fun t j ↦ edge (t,j)),endpoint,hvInj,heInj,hEndInj,hV,?_,hEnd⟩,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,hEndpoint⟩
  exact fun e ↦ ⟨rep e,physicalLabel_rep s e⟩

end LeanGeometry.Ilmanen1995
