module

public import LeanGeometry.Ilmanen1995.TriangleFlagRealization
public import LeanGeometry.Ilmanen1995.SynchronizedChordNodes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Canonical old-edge and old-vertex coordinates in the flag complex -/

namespace LeanGeometry.Ilmanen1995

open AffineMap Function Geometry Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

/-- The lower side of a flag reads the correct half of its original
triangle edge, with exact affine fraction and endpoint direction. -/
public theorem referenceFlagTriangle_bottom (i : Fin 3) (finish : Bool) (u : ℝ) :
    referenceFlagTriangle i finish (u,0) =
      coordinateTriangleEdge i (if finish then 1-u/2 else u/2) := by
  fin_cases i <;> cases finish <;> ext <;>
    norm_num [referenceFlagTriangle,referenceFlagCorner,referenceFlagCornerIndex,
      coordinateTriangleEdge,planarMeshTriangle_apply,
      show finRotate 3 (0 : Fin 3)=1 from rfl,show finRotate 3 (1 : Fin 3)=2 from rfl,
      show finRotate 3 (2 : Fin 3)=0 from rfl] <;> ring

namespace TriangleFlagIncidence

variable {V E T : Type*} [Finite V] [Finite E] [Finite T] (C : TriangleFlagIncidence V E T)
local notation "L" => V ⊕ (E ⊕ T)
local notation "Pt" => L → ℝ

/-- A point of an old edge traced through its midpoint in the finite
flag complex. The two endpoint weights and the midpoint weight keep
the original normalized parameter. -/
@[expose] public noncomputable def encodeEdge (a b : V) (e : E) (u : ℝ) : Pt :=
  max (1-2*u) 0 • labelPoint (Sum.inl a) +
    (2*min u (1-u)) • labelPoint (Sum.inr (Sum.inl e)) +
    max (2*u-1) 0 • labelPoint (Sum.inl b)

/-- Reversing an old physical edge only exchanges its endpoint labels
and reflects its original parameter. -/
public theorem encodeEdge_reverse (a b : V) (e : E) (u : ℝ) :
    (encodeEdge a b e (1-u) : Pt) = encodeEdge b a e u := by
  unfold encodeEdge
  rw [show 1-2*(1-u) = 2*u-1 by ring,show 2*(1-u)-1 = 1-2*u by ring,
    show 1-(1-u)=u by ring,min_comm (1-u) u]
  abel

/-- On an old closed edge, the whole-triangle barycentric encoding
restricts to the explicit canonical split path. -/
public theorem encodeTriangle_side (t : T) (i : Fin 3) (u : I) :
    C.encodeTriangle t (coordinateTriangleEdge i u.val) =
      encodeEdge (C.vertex t i) (C.vertex t (finRotate 3 i)) (C.edge t i) u.val := by
  by_cases h : u.val ≤ 1/2
  · have hz : ((2*u.val,0) : Plane) ∈ Δ := by
      change (0 ≤ 2*u.val ∧ 2*u.val ≤ 1) ∧ 0 ≤ (0:ℝ) ∧ 0 ≤ 1-2*u.val
      exact ⟨⟨by linarith [u.property.1],by linarith⟩,le_rfl,by linarith⟩
    have h' := C.encodeTriangle_flag (t,i,false) hz
    change C.encodeTriangle t (referenceFlagTriangle i false (2*u.val,0)) =
      C.flagAffine (t,i,false) (2*u.val,0) at h'
    rw [referenceFlagTriangle_bottom] at h'
    simp only [Bool.false_eq_true,ite_false,show 2*u.val/2 = u.val by ring] at h'
    rw [h']
    simp [flagAffine,flagVertex,localEndpoint,encodeEdge,
      max_eq_left (show 0 ≤ 1-2*u.val by linarith),max_eq_right (show 2*u.val-1 ≤ 0 by linarith),
      min_eq_left (show u.val ≤ 1-u.val by linarith)]
  · have hz : ((2*(1-u.val),0) : Plane) ∈ Δ := by
      change (0 ≤ 2*(1-u.val) ∧ 2*(1-u.val) ≤ 1) ∧
        0 ≤ (0:ℝ) ∧ 0 ≤ 1-2*(1-u.val)
      exact ⟨⟨by linarith [u.property.2],by linarith [lt_of_not_ge h]⟩,
        le_rfl,by linarith [lt_of_not_ge h]⟩
    have h' := C.encodeTriangle_flag (t,i,true) hz
    change C.encodeTriangle t (referenceFlagTriangle i true (2*(1-u.val),0)) =
      C.flagAffine (t,i,true) (2*(1-u.val),0) at h'
    rw [referenceFlagTriangle_bottom] at h'
    simp only [ite_true,show 1-2*(1-u.val)/2 = u.val by ring] at h'
    rw [h']
    simp [flagAffine,flagVertex,localEndpoint,encodeEdge,
      max_eq_right (show 1-2*u.val ≤ 0 by linarith [lt_of_not_ge h]),
      max_eq_left (show 0 ≤ 2*u.val-1 by linarith [lt_of_not_ge h]),
      min_eq_right (show 1-u.val ≤ u.val by linarith [lt_of_not_ge h])]
    rw [show 1-2*(1-u.val)=2*u.val-1 by ring]
    abel

private theorem referenceCorner_eq_side_zero (i : Fin 3) :
    referenceFlagCorner i = coordinateTriangleEdge i 0 := by
  fin_cases i <;> norm_num [referenceFlagCorner,coordinateTriangleEdge]

/-- Old corner labels are literally their separate basis points. -/
public theorem encodeTriangle_corner (t : T) (i : Fin 3) :
    C.encodeTriangle t (referenceFlagCorner i) = labelPoint (Sum.inl (C.vertex t i)) := by
  rw [referenceCorner_eq_side_zero,show (0:ℝ) = ((0:I):ℝ) from rfl,C.encodeTriangle_side]
  simp [encodeEdge]

/-- Any choice of the old side's orientation reads back the same
canonical physical edge path in the flag complex. -/
public theorem encodeTriangle_side_canonical (t : T) (i : Fin 3) (u : I) (r : Bool)
    (hStart : C.vertex t i = C.endpoint (C.edge t i) r)
    (hEnd : C.vertex t (finRotate 3 i) = C.endpoint (C.edge t i) (!r)) :
    C.encodeTriangle t (coordinateTriangleEdge i u.val) =
      encodeEdge (C.endpoint (C.edge t i) false) (C.endpoint (C.edge t i) true)
        (C.edge t i) (shoreParameter r u).val := by
  rw [C.encodeTriangle_side,hStart,hEnd]
  cases r
  · rfl
  · symm
    exact encodeEdge_reverse _ _ _ _

end TriangleFlagIncidence
end LeanGeometry.Ilmanen1995
