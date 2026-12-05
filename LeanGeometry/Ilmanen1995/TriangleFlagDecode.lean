module

public import LeanGeometry.Ilmanen1995.TriangleFlagBoundaryRealization
import Mathlib.Tactic.Ring

/-! # Recovering original reference coordinates from barycentric flags -/

namespace LeanGeometry.Ilmanen1995.TriangleFlagIncidence

open AffineMap Function Geometry Set
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {V E T : Type*} [Finite V] [Finite E] [Finite T] (C : TriangleFlagIncidence V E T)
local notation "L" => V ⊕ (E ⊕ T)
local notation "Pt" => L → ℝ

private noncomputable def refPoint (t : T) : L → Plane := by
  classical
  exact fun l ↦ match l with
    | .inl v => if h : ∃ i, C.vertex t i = v then referenceFlagCorner h.choose else 0
    | .inr (.inl e) =>
      if h : ∃ i, C.edge t i = e then coordinateTriangleEdge h.choose (1/2 : ℝ) else 0
    | .inr (.inr _) => (1/3,1/3)

omit [Finite V] [Finite E] [Finite T] in
private theorem refPoint_vertex (t : T) (i : Fin 3) :
    refPoint C t (.inl (C.vertex t i)) = referenceFlagCorner i := by
  classical
  have h : ∃ j, C.vertex t j = C.vertex t i := ⟨i,rfl⟩
  simp only [refPoint,dite_eq_left h]
  rw [C.vertex_injective t h.choose_spec]

omit [Finite V] [Finite E] [Finite T] in
private theorem refPoint_edge (t : T) (i : Fin 3) :
    refPoint C t (.inr (.inl (C.edge t i))) = coordinateTriangleEdge i (1/2 : ℝ) := by
  classical
  have h : ∃ j, C.edge t j = C.edge t i := ⟨i,rfl⟩
  simp only [refPoint,dite_eq_left h]
  rw [C.edge_injective t h.choose_spec]

/-- Label vectors recover the actual reference vertices, side midpoints
and center of one original triangle under a linear map. The definition
uses only injectivity of the labels within that triangle. -/
private noncomputable def decodeTriangle (t : T) : Pt →ₗ[ℝ] Plane :=
  (Pi.basisFun ℝ L).constr ℝ (refPoint C t)

private theorem decode_labelPoint (t : T) (l : L) :
    C.decodeTriangle t (labelPoint l) = refPoint C t l :=
  (Pi.basisFun ℝ L).constr_basis ℝ _ _

/-- The geometry encoding preserves an entire original triangle
injectively, including all six flag overlaps. -/
private theorem decodeTriangle_encode (t : T) (z : Δ) :
    C.decodeTriangle t (C.encodeTriangle t z.val) = z.val := by
  have hz : z.val ∈ ⋃ i : Fin 3, ⋃ finish : Bool, referenceFlagTriangle i finish '' Δ := by
    rw [iUnion_referenceFlagTriangles]
    exact z.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨b,y,hy,hY⟩ := mem_iUnion.mp hi
  rw [← hY]
  have h := C.encodeTriangle_flag (t,i,b) hy
  change C.encodeTriangle t (referenceFlagTriangle i b y) = _ at h
  rw [h]
  simp only [flagAffine,map_add,map_smul,decode_labelPoint,flagVertex,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,refPoint_vertex,refPoint_edge,localEndpoint]
  rw [referenceFlagTriangle,planarMeshTriangle_apply]
  rfl

public theorem encodeTriangle_injOn (t : T) : InjOn (C.encodeTriangle t) Δ := by
  intro z hz w hw he
  have h := congrArg (C.decodeTriangle t) he
  exact (C.decodeTriangle_encode t ⟨z,hz⟩).symm.trans (h.trans (C.decodeTriangle_encode t ⟨w,hw⟩))

open scoped Classical

/-- A coordinate basis label evaluates to its Kronecker symbol. -/
public theorem flagLabelPoint_apply (l r : L) : labelPoint l r = if l = r then 1 else 0 := by
  classical
  simp [labelPoint,Pi.basisFun_apply,Pi.single_apply,eq_comm]

/-- An original edge is encoded injectively in its own normalized
parameter, using its terminal vertex weight and half its midpoint weight. -/
public theorem encodeEdge_injOn {a b : V} (hne : a ≠ b) (e : E) :
    InjOn (fun u : ℝ ↦ (encodeEdge a b e u : Pt)) (Icc (0 : ℝ) 1) := by
  intro u hu v hv h
  have h1 := congrArg (fun z : Pt ↦ z (.inl b)) h
  have h2 := congrArg (fun z : Pt ↦ z (.inr (.inl e))) h
  have hCalc (w : ℝ) : max (2*w-1) 0 + min w (1-w) = w := by
    by_cases hl : w ≤ 1/2
    · rw [max_eq_right (show 2*w-1 ≤ 0 by linarith),min_eq_left (show w ≤ 1-w by linarith),zero_add]
    · rw [max_eq_left (show 0 ≤ 2*w-1 by linarith [lt_of_not_ge hl]),
        min_eq_right (show 1-w ≤ w by linarith [lt_of_not_ge hl])]
      ring
  simp [encodeEdge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,flagLabelPoint_apply,hne] at h1 h2
  linarith only [hCalc u,hCalc v,h1,h2]

end LeanGeometry.Ilmanen1995.TriangleFlagIncidence
