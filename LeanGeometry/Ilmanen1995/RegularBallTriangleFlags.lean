module

public import LeanGeometry.Ilmanen1995.MaterialTriangleFlagIncidence
public import LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence
public import LeanGeometry.Ilmanen1995.RegularBallAtlasGaussBonnet
public import LeanGeometry.Ilmanen1995.TriangleFlagEuler

/-! # The actual material cut carries the closed triangle flags -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function Set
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

/-- Every physical corner label of the regular cut is attained by a
triangle corner. The corner numbering here uses the outgoing side. -/
public theorem IndexedRegularBallCut.outgoingCornerLabel_surjective (hr : 0 ≤ r) :
    Surjective (fun c : C.Triangle × Fin 3 ↦ C.cornerLabel hr (c.1,c.2-1)) := by
  intro v
  have hv : C.vertexPoint v ∈ range C.cornerPoint := by
    cases v with
    | inl x => exact x.property.1
    | inr x => exact x.property.1
  obtain ⟨⟨t,j⟩,hj⟩ := hv
  refine ⟨(t,j+1),C.vertexPoint_injective ?_⟩
  rw [C.vertexPoint_cornerLabel]
  simpa only [add_sub_cancel_right] using hj

/-- The true regular-ball triangles and their paired physical sides
determine the flag complex incidence, with both classes of material
vertices retained. No distinct-edge or endpoint condition is imposed
in addition to the geometry. -/
public theorem IndexedRegularBallCut.exists_materialFlagIncidence
    {EI EB : Type u} (hr : 0 ≤ r) (sides : C.Triangle × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (hPair : ∀ e : EI, ∃ rev : Bool, ∀ t : I,
      let a := sides.symm (.inl (e,0))
      let b := sides.symm (.inl (e,1))
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
        C.materialFace b.1 (closedCoordinateTriangleSide b.2 (shoreParameter rev t)).val) :
    ∃ T : TriangleFlagIncidence (C.InteriorVertex ⊕ C.BoundaryVertex) (EI ⊕ EB) C.Triangle,
      (∀ i j, T.vertex i j = C.cornerLabel hr (i,j-1)) ∧
      (∀ i j, T.edge i j = physicalTriangleEdgeLabel sides (i,j)) ∧
      ∀ e b, let a := physicalTriangleEdgeRepresentative sides e
        C.vertexPoint (T.endpoint e b) =
          C.materialFace a.1 (closedCoordinateTriangleSide a.2 (if b then 1 else 0)).val := by
  refine exists_materialTriangleFlagIncidence (fun i z ↦ C.materialFace i z.val)
    (fun i _ _ h ↦ Subtype.ext (C.materialFace_injOn i (Subtype.property _) (Subtype.property _) h))
    sides hPair (fun i j ↦ C.cornerLabel hr (i,j-1)) C.vertexPoint C.vertexPoint_injective
    (C.outgoingCornerLabel_surjective hr) ?_
  intro i j
  rw [C.vertexPoint_cornerLabel]
  change C.materialFace i (referenceTriangleCorner (j-1+1)) =
    C.materialFace i (referenceTriangleCorner j)
  rw [sub_add_cancel]

/-- A topological realization of the actual coarse incidences by their
flag complex computes the singular Euler characteristic of the closed
cut. This is the same vertex, edge and face count as Gauss–Bonnet. -/
public theorem IndexedRegularBallCut.materialEulerCharacteristic_of_flagHomeomorph
    {EI EB : Type u} [Finite EI] [Finite EB]
    (T : TriangleFlagIncidence (C.InteriorVertex ⊕ C.BoundaryVertex) (EI ⊕ EB) C.Triangle)
    (H : T.complex.space ≃ₜ ↥(S.position ⁻¹' Metric.closedBall y r)) :
    materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) =
      (Nat.card C.InteriorVertex : ℤ) + Nat.card C.BoundaryVertex -
      Nat.card EI - Nat.card EB + Nat.card C.Triangle := by
  classical
  let : Fintype (C.InteriorVertex ⊕ C.BoundaryVertex) := Fintype.ofFinite _
  let : Fintype (EI ⊕ EB) := Fintype.ofFinite _
  let : Fintype C.Triangle := Fintype.ofFinite _
  rw [← materialEulerCharacteristic_congr H,T.materialEulerCharacteristic_flagComplex]
  simp only [Nat.card_sum,Nat.cast_add]
  abel

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
