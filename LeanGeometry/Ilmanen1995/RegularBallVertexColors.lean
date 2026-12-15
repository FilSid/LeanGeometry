module

public import LeanGeometry.Ilmanen1995.TriangleFlagComponents
public import LeanGeometry.Ilmanen1995.RegularBallFlagEuler
import all LeanGeometry.Ilmanen1995.TriangleFlagComponents
import all LeanGeometry.Ilmanen1995.RegularBallMaterialDirections
import all LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence
import Mathlib.Tactic.FinCases

/-! # The Euler bound from the actual corner and edge incidences -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped unitInterval

namespace ProperImmersedSurfaceSlice

universe u v

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle

variable {M A : Type u} {E : Type v} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Plane M] [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d) {EI EB : Type u} (B : C.ClosedSideIncidence EI EB)

local notation "cut" => S.position ⁻¹' Metric.closedBall y r
local notation "vertices" => C.InteriorVertex ⊕ C.BoundaryVertex
local notation "FlagTable" => TriangleFlagIncidence (vertices) (EI ⊕ EB) C.Triangle

omit [T2Space M] in
private theorem face_compact (i : C.Triangle) : IsCompact (C.materialFace i '' Δ) :=
  isCompact_standardCoordinateTriangle.image_of_continuousOn
    fun _ hz ↦ (materialFace_continuousAt C i hz).continuousWithinAt

private theorem face_color (Q : C.Triangle → Prop)
    (hh : ∀ i j, (C.materialFace i '' Δ ∩ C.materialFace j '' Δ).Nonempty → Q i → Q j) :
    IsClopen ((Subtype.val : ↥(cut) → M) ⁻¹' (⋃ i ∈ {i | Q i}, C.materialFace i '' Δ)) := by
  let Z (R : C.Triangle → Prop) := ⋃ i ∈ {i | R i}, C.materialFace i '' Δ
  have hc (R : C.Triangle → Prop) :
      IsClosed ((Subtype.val : ↥(cut) → M) ⁻¹' Z R) :=
    ((Set.toFinite _).isClosed_biUnion fun i _ ↦ (face_compact C i).isClosed).preimage
      continuous_subtype_val
  refine ⟨hc Q,isClosed_compl_iff.mp ?_⟩
  suffices ((Subtype.val : ↥(cut) → M) ⁻¹' Z Q)ᶜ =
      Subtype.val ⁻¹' Z (fun i ↦ ¬ Q i) by rw [this]; exact hc _
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, C.materialFace i '' Δ by
      rw [C.iUnion_materialFace]; exact x.property)
    exact mem_iUnion₂.mpr ⟨i,show ¬ Q i from fun h ↦ hx (mem_iUnion₂.mpr ⟨i,h,hi⟩),hi⟩
  · intro hx hy
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
    exact hi (hh j i ⟨_,hj',hi'⟩ hj)

private theorem component_face :
    ∃ t : ConnectedComponents ↥(cut) → C.Triangle,
      ∀ Q : C.Triangle → Prop,
        (∀ i j, (C.materialFace i '' Δ ∩ C.materialFace j '' Δ).Nonempty → Q i → Q j) →
        (∀ k, Q (t k)) → ∀ i, Q i := by
  choose x hx using (ConnectedComponents.surjective_coe (α := ↥(cut)))
  have hh (k : ConnectedComponents ↥(cut)) :
      ∃ i, (x k).val ∈ C.materialFace i '' Δ := by
    rw [← mem_iUnion,C.iUnion_materialFace]
    exact (x k).property
  choose t ht using hh
  refine ⟨t,fun Q hQ h i ↦ ?_⟩
  have hi := mem_image_of_mem (C.materialFace i) (materialReferenceTriangleVertex 0).property
  let y' : ↥(cut) := ⟨_,by rw [← C.iUnion_materialFace]; exact mem_iUnion.mpr ⟨i,hi⟩⟩
  let k' := ConnectedComponents.mk y'
  have hy : y' ∈ connectedComponent (x k') := by
    rw [ConnectedComponents.coe_eq_coe.mp (hx k')]
    exact mem_connectedComponent
  have hm := (face_color C Q hQ).connectedComponent_subset
    (x := x k') (mem_iUnion₂.mpr ⟨t k',h k',ht k'⟩) hy
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hm
  exact hQ j i ⟨_,hj',hi⟩ hj

omit [T2Space M] in
private theorem endpoint_color (T : FlagTable) (P : (vertices) → Prop)
    (he : ∀ e, T.EndsAgree P e) (i : C.Triangle) (j : Fin 3) :
    P (T.vertex i 0) ↔ P (T.endpoint (T.edge i j) false) := by
  have hm : T.endpoint (T.edge i j) false ∈
      ({T.vertex i j,T.vertex i (finRotate 3 j)} : Set (vertices)) := by
    rw [T.sideEndpoints]; simp
  rcases (show _ = _ ∨ _ = _ from hm) with h | h
  · rw [h]
    exact (T.triangle_constant P he i _).symm
  · rw [h]
    exact (T.triangle_constant P he i _).symm

omit [T2Space M] in
private theorem vertex_compatibility (T : FlagTable)
    (hv : ∀ i j, C.vertexPoint (T.vertex i j) = C.materialFace i (referenceTriangleCorner j))
    (hS : ∀ i j, T.edge i j = physicalTriangleEdgeLabel B.sides (i,j))
    (P : (vertices) → Prop) (he : ∀ e, T.EndsAgree P e)
    (i j : C.Triangle) (hx : (C.materialFace i '' Δ ∩ C.materialFace j '' Δ).Nonempty) :
    P (T.vertex i 0) → P (T.vertex j 0) := by
  obtain ⟨_,⟨z,hz,rfl⟩,w,hw,he'⟩ := hx
  rcases C.materialEquality_classify_closedStrata B i j ⟨z,hz⟩ ⟨w,hw⟩ he'.symm with
    h | h | h
  · rw [h.1]
    exact id
  · obtain ⟨e,a,b,s,t,hr,_⟩ := h
    have hE : T.edge i a = T.edge j b := by
      rw [hS,hS]
      rcases hr with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [physicalTriangleEdgeLabel,ha,hb]
    rw [endpoint_color C T P he i a,endpoint_color C T P he j b,hE]
    exact id
  · obtain ⟨a,b,ha,hb⟩ := h
    have hc : T.vertex i a = T.vertex j b := by
      apply C.vertexPoint_injective
      rw [hv,hv,← ha,← hb]
      exact he'.symm
    rw [← T.triangle_constant P he i a,← T.triangle_constant P he j b,hc]
    exact id

private theorem euler_le_of_free [Finite EI] [Finite EB] [Finite (ConnectedComponents ↥(cut))]
    (hr : 0 ≤ r) (hf : ∀ T : FlagTable,
      (∀ i j, T.edge i j = physicalTriangleEdgeLabel B.sides (i,j)) → T.FreeSides) :
    materialEulerCharacteristic ↥(cut) ≤ (Nat.card (ConnectedComponents ↥(cut)) : ℤ) := by
  obtain ⟨T,hv,hS,_⟩ := C.exists_materialFlagIncidence hr B.sides B.paired
  have hV (i j) : C.vertexPoint (T.vertex i j) = C.materialFace i (referenceTriangleCorner j) := by
    rw [hv,C.vertexPoint_cornerLabel]
    change C.materialFace i (referenceTriangleCorner (j-1+1)) = _
    rw [sub_add_cancel]
  obtain ⟨t,ht⟩ := component_face C
  have h := T.euler_bound (hf T hS) (fun k ↦ T.vertex (t k) 0) (by
    intro P he hp v
    have hh := ht (fun i ↦ P (T.vertex i 0)) (vertex_compatibility C B T hV hS P he) hp
    obtain ⟨⟨i,j⟩,rfl⟩ := T.vertex_surjective v
    exact (T.triangle_constant P he i j).mpr (hh _))
  rw [C.materialEulerCharacteristic_of_closedSides hr B]
  simp only [Nat.card_sum,Nat.cast_add] at h
  omega

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
