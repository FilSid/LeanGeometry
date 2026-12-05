module

public import LeanGeometry.Ilmanen1995.RegularBallTriangleFlags
public import LeanGeometry.Ilmanen1995.TriangleFlagMaterialFibers
public import LeanGeometry.Ilmanen1995.TriangleFlagQuotient
import all LeanGeometry.Ilmanen1995.SharedEdgeGaussBonnet

/-! # Singular Euler characteristic of the actual conforming regular cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set Topology
open scoped unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

universe u v
variable {M A : Type u} {E : Type v} [TopologicalSpace M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

set_option maxHeartbeats 1800000 in
/-- The barycentric flag realization is homeomorphic to the true closed
material cut. The model uses exactly the given native triangles and
physical edge labels. Shared edge parameters and corner identities
determine the actual material point fibers. -/
public theorem IndexedRegularBallCut.exists_flagHomeomorph_of_closedSides [T2Space M]
    {EI EB : Type u} [Finite EI] [Finite EB]
    (hr : 0 ≤ r) (B : C.ClosedSideIncidence EI EB) :
    ∃ T : TriangleFlagIncidence (C.InteriorVertex ⊕ C.BoundaryVertex) (EI ⊕ EB) C.Triangle,
      ∃ H : T.complex.space ≃ₜ ↥(S.position ⁻¹' Metric.closedBall y r),
        ∀ i (z : Δ) (hz : T.encodeTriangle i z.val ∈ T.complex.space),
          (H ⟨T.encodeTriangle i z.val,hz⟩).val = C.materialFace i z.val := by
  classical
  obtain ⟨T,hVertex,hEdge,hEndpoint⟩ := C.exists_materialFlagIncidence hr B.sides B.paired
  let p (i : C.Triangle) (z : Δ) := C.materialFace i z.val
  let rep := physicalTriangleEdgeRepresentative B.sides
  let edgePath (e : EI ⊕ EB) (t : I) := p (rep e).1 (closedCoordinateTriangleSide (rep e).2 t)
  choose rev hRev using triangleSide_eq_physicalRepresentative p B.sides B.paired
  let dir (i : C.Triangle) (j : Fin 3) := rev (i,j)
  have hSide (i : C.Triangle) (j : Fin 3) (u : I) :
      p i (closedCoordinateTriangleSide j u) = edgePath (T.edge i j) (shoreParameter (dir i j) u) := by
    rw [hEdge]
    exact hRev (i,j) u
  have hCorner (i : C.Triangle) (j : Fin 3) :
      p i (materialReferenceTriangleVertex j) = C.vertexPoint (T.vertex i j) := by
    rw [hVertex,C.vertexPoint_cornerLabel]
    change C.materialFace i (referenceTriangleCorner j) =
      C.materialFace i (referenceTriangleCorner (j-1+1))
    rw [sub_add_cancel]
  have hTip (e : EI ⊕ EB) (b : Bool) :
      edgePath e (if b then 1 else 0) = C.vertexPoint (T.endpoint e b) :=
    (hEndpoint e b).symm
  have hStart (i : C.Triangle) (j : Fin 3) :
      T.vertex i j = T.endpoint (T.edge i j) (dir i j) := by
    apply C.vertexPoint_injective
    have h := hSide i j 0
    rw [closedCoordinateTriangleSide_start,hCorner] at h
    have hr : shoreParameter (dir i j) 0 = if dir i j then 1 else 0 := by
      cases dir i j <;> simp [shoreParameter]
    exact h.trans ((congrArg (edgePath (T.edge i j)) hr).trans (hTip _ _))
  have hEnd (i : C.Triangle) (j : Fin 3) :
      T.vertex i (finRotate 3 j) = T.endpoint (T.edge i j) (!(dir i j)) := by
    apply C.vertexPoint_injective
    have h := hSide i j 1
    rw [closedCoordinateTriangleSide_finish,hCorner] at h
    have hr : shoreParameter (dir i j) 1 = if !(dir i j) then 1 else 0 := by
      cases dir i j <;> simp [shoreParameter]
    exact h.trans ((congrArg (edgePath (T.edge i j)) hr).trans (hTip _ _))
  have hPathInj (e : EI ⊕ EB) : Injective (edgePath e) := by
    intro a b hab
    apply Subtype.ext
    apply injective_coordinateTriangleEdge (rep e).2
    exact C.materialFace_injOn (rep e).1
      (closedCoordinateTriangleSide (rep e).2 a).property
      (closedCoordinateTriangleSide (rep e).2 b).property hab
  have hExact (i j : C.Triangle) (z w : Δ) (h : p i z = p j w) :
      T.materialFlagCoincidence dir i j z w := by
    rcases C.materialEquality_classify_closedStrata B i j z w h with hId | hSides | hCorners
    · exact Or.inl hId
    · obtain ⟨e,a,b,s,t,hRank,_,_,rfl,rfl⟩ := hSides
      have he : T.edge i a = T.edge j b := by
        rw [hEdge,hEdge]
        rcases hRank with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
          simp [physicalTriangleEdgeLabel,h0,h1]
      have hParam := (hSide i a s).symm.trans (h.trans (hSide j b t))
      rw [← he] at hParam
      exact Or.inr (Or.inl ⟨a,b,s,t,rfl,rfl,he,hPathInj _ hParam⟩)
    · obtain ⟨a,b,ha,hb⟩ := hCorners
      have hz : z = materialReferenceTriangleVertex a := Subtype.ext ha
      have hw : w = materialReferenceTriangleVertex b := Subtype.ext hb
      have hEq : T.vertex i a = T.vertex j b := C.vertexPoint_injective
        ((hCorner i a).symm.trans ((congrArg (p i) hz).symm.trans
          (h.trans ((congrArg (p j) hw).trans (hCorner j b)))))
      exact Or.inr (Or.inr ⟨a,b,hz,hw,hEq⟩)
  have hp (i : C.Triangle) : Continuous (p i) := by
    have he : p i = fun z : Δ ↦ ((C.pieces i.1).lift i.2 z).project.val := funext (C.material i.1 i.2)
    rw [he]
    exact (continuous_subtype_val.comp MaterialCutOpen.continuous_project).comp
      ((C.pieces i.1).closedLift i.2).continuous
  have hP : (⋃ i, range (p i)) = S.position ⁻¹' Metric.closedBall y r := by
    rw [← C.iUnion_materialFace]
    refine iUnion_congr fun i ↦ ?_
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  obtain ⟨H,hH⟩ := T.exists_homeomorph_flagComplex_of_materialIncidences _ p hp hP dir
    C.vertexPoint edgePath hStart hEnd hSide hTip hExact
  exact ⟨T,H,hH⟩

/-- The finite count of the native conforming mesh is the singular
Euler characteristic over F₂ of the actual closed regular section. -/
public theorem IndexedRegularBallCut.materialEulerCharacteristic_of_closedSides [T2Space M]
    {EI EB : Type u} [Finite EI] [Finite EB] (hr : 0 ≤ r) (B : C.ClosedSideIncidence EI EB) :
    materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) =
      (Nat.card C.InteriorVertex : ℤ) + Nat.card C.BoundaryVertex -
      Nat.card EI - Nat.card EB + Nat.card C.Triangle := by
  obtain ⟨T,H,_⟩ := C.exists_flagHomeomorph_of_closedSides hr B
  exact C.materialEulerCharacteristic_of_flagHomeomorph T H

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
