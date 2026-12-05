module

public import LeanGeometry.Ilmanen1995.TriangleFlagQuotient
public import LeanGeometry.Ilmanen1995.TriangleFlagDecode
public import LeanGeometry.Ilmanen1995.MaterialSubchordSides
import Mathlib.Tactic.Linarith

/-! # Material point fibers are exactly affine flag fibers -/

namespace LeanGeometry.Ilmanen1995.TriangleFlagIncidence

open Function Geometry Set Topology
open scoped unitInterval Classical

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {V E T : Type*} [Finite V] [Finite E] [Finite T] (C : TriangleFlagIncidence V E T)
local notation "L" => V ⊕ (E ⊕ T)
local notation "Pt" => L → ℝ

/-- The original reference corner, as a point of the closed triangle. -/
@[expose] public def oldFlagCorner (i : Fin 3) : Δ :=
  ⟨referenceFlagCorner i,by fin_cases i <;> norm_num [referenceFlagCorner,standardCoordinateTriangle]⟩

/-- A point identification of old triangles is either an identical
reference point, an identification along a labeled edge with the same
physical parameter, or a common physical vertex label. -/
@[expose] public def materialFlagCoincidence (r : T → Fin 3 → Bool)
    (i j : T) (z w : Δ) : Prop :=
  (i = j ∧ z = w) ∨
  (∃ e e' : Fin 3, ∃ s t : I, z = closedCoordinateTriangleSide e s ∧
    w = closedCoordinateTriangleSide e' t ∧ C.edge i e = C.edge j e' ∧
      shoreParameter (r i e) s = shoreParameter (r j e') t) ∨
  (∃ e e' : Fin 3, z = oldFlagCorner e ∧ w = oldFlagCorner e' ∧ C.vertex i e = C.vertex j e')

private theorem flagAffine_center_eval
    (p : T × (Fin 3 × Bool)) (z : Plane) (t : T) :
    C.flagAffine p z (.inr (.inr t)) = if p.1 = t then z.2 else 0 := by
  classical
  simp [flagAffine,flagVertex,flagLabelPoint_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

private theorem encodeEdge_midpoint_eval (a b : V) (e g : E) (s : ℝ) :
    (encodeEdge a b e s : Pt) (.inr (.inl g)) = if e = g then 2*min s (1-s) else 0 := by
  classical
  simp [encodeEdge,flagLabelPoint_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

private theorem encodeEdge_tip (a b : V) (e : E) (tip : Bool) :
    (encodeEdge a b e (if tip then 1 else 0) : Pt) = labelPoint (.inl (if tip then b else a)) := by
  cases tip <;> norm_num [encodeEdge]

private theorem exists_side_of_zero_flag_center (t : T) (z : Δ)
    (hz : C.encodeTriangle t z.val (.inr (.inr t)) = 0) :
    ∃ (i : Fin 3) (u : I), z = closedCoordinateTriangleSide i u := by
  have hz' : z.val ∈ ⋃ i : Fin 3, ⋃ b : Bool, referenceFlagTriangle i b '' Δ := by
    rw [iUnion_referenceFlagTriangles]
    exact z.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz'
  obtain ⟨b,y,hy,hY⟩ := mem_iUnion.mp hi
  have h := C.encodeTriangle_flag (t,i,b) hy
  change C.encodeTriangle t (referenceFlagTriangle i b y) = _ at h
  rw [← hY,h,flagAffine_center_eval] at hz
  have hY₂ : y.2 = 0 := by simpa using hz
  have hU : (if b then 1-y.1/2 else y.1/2) ∈ Icc (0 : ℝ) 1 := by
    have hY₀ := hy.1.1
    have hY₁ := hy.1.2
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith
  refine ⟨i,⟨_,hU⟩,Subtype.ext ?_⟩
  change z.val = coordinateTriangleEdge i (if b then 1-y.1/2 else y.1/2)
  have hY_eq : y = (y.1,0) := Prod.ext rfl hY₂
  exact hY.symm.trans ((congrArg (referenceFlagTriangle i b) hY_eq).trans
    (referenceFlagTriangle_bottom i b y.1))

/-- Exact equality of two encoded old chart points is equivalent to
equality of their actual material points. Only the pointwise old
incidence classification and the actual closed edge and vertex
readouts are used. -/
public theorem encodeTriangle_eq_iff_material
    {M : Type*} (p : T → Δ → M)
    (r : T → Fin 3 → Bool) (vPoint : V → M) (edgePath : E → I → M)
    (hStart : ∀ i e, C.vertex i e = C.endpoint (C.edge i e) (r i e))
    (hEnd : ∀ i e, C.vertex i (finRotate 3 e) = C.endpoint (C.edge i e) (!(r i e)))
    (hSide : ∀ i e (u : I), p i (closedCoordinateTriangleSide e u) =
      edgePath (C.edge i e) (shoreParameter (r i e) u))
    (hTip : ∀ e (b : Bool), edgePath e (if b then 1 else 0) = vPoint (C.endpoint e b))
    (hExact : ∀ i j (z w : Δ), p i z = p j w → C.materialFlagCoincidence r i j z w)
    (i j : T) (z w : Δ) :
    C.encodeTriangle i z.val = C.encodeTriangle j w.val ↔ p i z = p j w := by
  constructor
  · intro h
    by_cases hij : i = j
    · subst j
      exact congrArg (p i) (Subtype.ext (C.encodeTriangle_injOn i z.property w.property h))
    · have hZero (i j : T) (z w : Δ) (hne : i ≠ j)
          (h : C.encodeTriangle i z.val = C.encodeTriangle j w.val) :
          C.encodeTriangle i z.val (.inr (.inr i)) = 0 := by
        have hw : w.val ∈ ⋃ i : Fin 3, ⋃ b : Bool, referenceFlagTriangle i b '' Δ := by
          rw [iUnion_referenceFlagTriangles]
          exact w.property
        obtain ⟨e,he⟩ := mem_iUnion.mp hw
        obtain ⟨b,x,hx,he⟩ := mem_iUnion.mp he
        have hF := C.encodeTriangle_flag (j,e,b) hx
        change C.encodeTriangle j (referenceFlagTriangle e b x) = _ at hF
        rw [h,← he,hF,flagAffine_center_eval,ite_eq_right (Ne.symm hne)]
      obtain ⟨e,u,rfl⟩ := exists_side_of_zero_flag_center C i z (hZero i j z w hij h)
      obtain ⟨e',u',rfl⟩ := exists_side_of_zero_flag_center C j w (hZero j i w _ (Ne.symm hij) h.symm)
      rw [hSide,hSide]
      change C.encodeTriangle i (coordinateTriangleEdge e u.val) =
        C.encodeTriangle j (coordinateTriangleEdge e' u'.val) at h
      rw [C.encodeTriangle_side_canonical i e u _ (hStart i e) (hEnd i e),
        C.encodeTriangle_side_canonical j e' u' _ (hStart j e') (hEnd j e')] at h
      let s := shoreParameter (r i e) u
      let t := shoreParameter (r j e') u'
      by_cases hE : C.edge i e = C.edge j e'
      · rw [← hE]
        have hNe : C.endpoint (C.edge i e) false ≠ C.endpoint (C.edge i e) true :=
          (C.endpoint_injective (C.edge i e)).ne Bool.false_ne_true
        have h' := encodeEdge_injOn hNe (C.edge i e) s.property t.property (by simpa only [← hE] using h)
        exact congrArg (edgePath (C.edge i e)) (Subtype.ext h')
      · have hEdgeZero {e g : E} {s t : I} (hne : e ≠ g)
            (h : (encodeEdge (C.endpoint e false) (C.endpoint e true) e s.val : Pt) =
              encodeEdge (C.endpoint g false) (C.endpoint g true) g t.val) :
            ∃ b : Bool, s = if b then 1 else 0 := by
          have h' := congrArg (fun z : Pt ↦ z (.inr (.inl e))) h
          rw [encodeEdge_midpoint_eval,encodeEdge_midpoint_eval,ite_eq_left rfl,
            ite_eq_right hne.symm] at h'
          by_cases h0 : s.val = 0
          · exact ⟨false,Subtype.ext h0⟩
          · by_cases h1 : s.val = 1
            · exact ⟨true,Subtype.ext h1⟩
            · have hn := lt_of_le_of_ne s.property.1 (Ne.symm h0)
              have hn' := sub_pos.mpr (lt_of_le_of_ne s.property.2 h1)
              have hPos := lt_min hn hn'
              linarith
        obtain ⟨b,hs⟩ := hEdgeZero (s := s) (t := t) hE h
        obtain ⟨b',ht⟩ := hEdgeZero (s := t) (t := s) (Ne.symm hE) h.symm
        change edgePath (C.edge i e) s = edgePath (C.edge j e') t
        rw [hs,ht,hTip,hTip]
        change (encodeEdge (C.endpoint (C.edge i e) false) (C.endpoint (C.edge i e) true)
          (C.edge i e) s.val : Pt) = encodeEdge (C.endpoint (C.edge j e') false)
            (C.endpoint (C.edge j e') true) (C.edge j e') t.val at h
        have hX (e : E) (b : Bool) :
            (encodeEdge (C.endpoint e false) (C.endpoint e true) e
              ((if b then (1 : I) else 0) : I).val : Pt) = labelPoint (.inl (C.endpoint e b)) := by
          cases b
          · exact encodeEdge_tip _ _ _ false
          · exact encodeEdge_tip _ _ _ true
        rw [hs,ht,hX,hX] at h
        exact congrArg vPoint (Sum.inl.inj (labelPoint.injective h))
  · intro h
    rcases hExact i j z w h with ⟨rfl,rfl⟩ | h | h
    · rfl
    · obtain ⟨e,e',u,u',rfl,rfl,hE,hU⟩ := h
      change C.encodeTriangle i (coordinateTriangleEdge e u.val) =
        C.encodeTriangle j (coordinateTriangleEdge e' u'.val)
      rw [C.encodeTriangle_side_canonical i e u _ (hStart i e) (hEnd i e),
        C.encodeTriangle_side_canonical j e' u' _ (hStart j e') (hEnd j e'),hE,hU]
    · obtain ⟨e,e',rfl,rfl,he⟩ := h
      change C.encodeTriangle i (referenceFlagCorner e) = C.encodeTriangle j (referenceFlagCorner e')
      rw [C.encodeTriangle_corner,C.encodeTriangle_corner,he]

/-- The actual closed material triangle cover is homeomorphic to its
finite geometric flag subdivision once the original side and vertex
identifications have been classified. No homeomorphism of the quotient
or of a model disk occurs among the inputs. -/
public theorem exists_homeomorph_flagComplex_of_materialIncidences
    {M : Type*} [TopologicalSpace M] [T2Space M] (A : Set M)
    (p : T → Δ → M) (hp : ∀ t, Continuous (p t))
    (hA : (⋃ t, range (p t)) = A)
    (r : T → Fin 3 → Bool) (vPoint : V → M) (edgePath : E → I → M)
    (hStart : ∀ i e, C.vertex i e = C.endpoint (C.edge i e) (r i e))
    (hEnd : ∀ i e, C.vertex i (finRotate 3 e) = C.endpoint (C.edge i e) (!(r i e)))
    (hSide : ∀ i e (u : I), p i (closedCoordinateTriangleSide e u) =
      edgePath (C.edge i e) (shoreParameter (r i e) u))
    (hTip : ∀ e (b : Bool), edgePath e (if b then 1 else 0) = vPoint (C.endpoint e b))
    (hExact : ∀ i j (z w : Δ), p i z = p j w → C.materialFlagCoincidence r i j z w) :
    ∃ H : C.complex.space ≃ₜ A, ∀ i (z : Δ),
      ∀ h : C.encodeTriangle i z.val ∈ C.complex.space,
        (H ⟨C.encodeTriangle i z.val,h⟩).val = p i z :=
  C.exists_homeomorph_flagComplex_of_materialFibers A p hp hA
    (C.encodeTriangle_eq_iff_material p r vPoint edgePath hStart hEnd hSide hTip hExact)

end LeanGeometry.Ilmanen1995.TriangleFlagIncidence
