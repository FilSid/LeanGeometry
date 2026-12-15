module

public import LeanGeometry.Ilmanen1995.RegularBallVertexColors
public import LeanGeometry.Ilmanen1995.SurfaceFiniteFrontier
import all LeanGeometry.Ilmanen1995.TriangleFlagComponents
import all LeanGeometry.Ilmanen1995.RegularBallMaterialDirections
import all LeanGeometry.Ilmanen1995.RegularBallClosedTriangleIncidence
import all LeanGeometry.Ilmanen1995.RegularBallVertexColors
import all LeanGeometry.Ilmanen1995.SurfaceFiniteFrontier
import Mathlib.Tactic.FinCases

/-! # Closed families of material triangles and the Euler bound -/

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
private theorem exists_opposite_open_side (a b : C.Triangle × Fin 3)
    (hne : a ≠ b) (he : physicalTriangleEdgeLabel B.sides a = physicalTriangleEdgeLabel B.sides b)
    (t : ℝ) (ht : t ∈ Ioo 0 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, C.materialFace a.1 (coordinateTriangleEdge a.2 t) =
      C.materialFace b.1 (coordinateTriangleEdge b.2 s) := by
  let v : I := ⟨t,ht.1.le,ht.2.le⟩
  unfold physicalTriangleEdgeLabel at he
  rcases ha : B.sides a with ⟨e,i⟩ | e <;> rcases hb : B.sides b with ⟨f,j⟩ | f <;>
    simp only [ha,hb,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,id_eq,reduceCtorEq] at he
  · subst f
    obtain ⟨rev, hrev⟩ := B.paired e
    let w := shoreParameter rev v
    refine ⟨w.val,shoreParameter_strict rev v ht,?_⟩
    fin_cases i <;> fin_cases j
    · exact (hne (B.sides.injective (ha.trans hb.symm))).elim
    · change B.sides a = .inl (e,0) at ha
      change B.sides b = .inl (e,1) at hb
      have h := hrev v
      rw [← ha,← hb,B.sides.symm_apply_apply,B.sides.symm_apply_apply] at h
      exact h
    · change B.sides a = .inl (e,1) at ha
      change B.sides b = .inl (e,0) at hb
      have h := hrev w
      rw [← ha,← hb,B.sides.symm_apply_apply,B.sides.symm_apply_apply,
        show shoreParameter rev w = v from shoreParameter_involutive rev v] at h
      exact h.symm
    · exact (hne (B.sides.injective (ha.trans hb.symm))).elim
  subst f
  exact (hne (B.sides.injective (ha.trans hb.symm))).elim

local notation "faces" => fun Q : Set C.Triangle ↦ ⋃ i ∈ Q, C.materialFace i '' Δ

private theorem closed_face_union_open
    (Q : Set C.Triangle) (hop : ∀ i ∈ Q, ∀ j : Fin 3, ∃ u ∈ Q, ∃ l : Fin 3,
      physicalTriangleEdgeLabel B.sides (u,l) = physicalTriangleEdgeLabel B.sides (i,j) ∧ u ≠ i) :
    IsOpen ((faces) Q) := by
  let Z := (faces) Q
  have hm (i) (hi : i ∈ Q) : C.materialFace i '' Δ ⊆ Z :=
    fun _ hx ↦ mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have hc (A : Set C.Triangle) : IsClosed ((faces) A) :=
    (Set.toFinite _).isClosed_biUnion fun i _ ↦ (face_compact C i).isClosed
  have hin (i) (hi : i ∈ Q) : C.materialFace i '' interior Δ ⊆ interior Z :=
    interior_maximal ((image_mono interior_subset).trans (hm i hi))
      (C.isOpen_materialFace_image_interior i)
  refine FiniteFrontier.isOpen_of_finite_exception (hc Q) ?_ (finite_range C.cornerPoint) ?_
  ·
    intro x hx
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp hx
    have hh : ∃ᶠ w in 𝓝 z, w ∈ interior Δ :=
      mem_closure_iff_frequently.mp (closure_interior_standardTriangle.symm ▸ hz)
    exact mem_closure_iff_frequently.mpr ((materialFace_continuousAt C i hz).tendsto.frequently
      (hh.mono fun w hw ↦ hin i hi (mem_image_of_mem _ hw)))
  intro x hx hcorner
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_iUnion₂.mp hx
  rcases standardTriangle_mem_corner_or_openSide_or_interior hz with ⟨j,rfl⟩ | ⟨j,t,ht,rfl⟩ | hint
  · exact (hcorner ⟨(i,j-1), by
      change C.materialFace i (referenceTriangleCorner (j-1+1)) = _
      rw [sub_add_cancel]⟩).elim
  · obtain ⟨u,hu,l,he,hne⟩ := hop i hi j
    have hab : (i,j) ≠ (u,l) := fun h ↦ hne (congrArg Prod.fst h.symm)
    obtain ⟨s,hs,hpair⟩ := exists_opposite_open_side C B (i,j) (u,l) hab he.symm _ ht
    let w := C.materialFace i (coordinateTriangleEdge j t.val)
    have hsph : w ∉ S.position ⁻¹' Metric.sphere y r :=
      fun hw ↦ hne (C.triangle_eq_of_mem_openSphereSide (i,j) ht hw u
        (coordinateTriangleEdge_mem l ⟨hs.1.le,hs.2.le⟩) hpair.symm)
    have hcl : w ∈ cut := C.iUnion_materialFace ▸ mem_iUnion.mpr
      ⟨i,mem_image_of_mem _ hz⟩
    have hball : w ∈ S.position ⁻¹' Metric.ball y r :=
      lt_of_le_of_ne (Metric.mem_closedBall.mp hcl) (fun h ↦ hsph (Metric.mem_sphere.mpr h))
    have hout : w ∉ (faces) Qᶜ := by
      intro hw
      obtain ⟨m,hm',a,ha,heq⟩ := mem_iUnion₂.mp hw
      rcases C.triangle_eq_of_mem_paired_openSides (i,j) (u,l) hab ht hs hpair m ha heq
        with h | h
      · exact hm' (h.symm ▸ hi)
      · exact hm' (h.symm ▸ hu)
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem
      ((Metric.isOpen_ball.preimage S.proper.continuous).mem_nhds hball)
      ((hc Qᶜ).isOpen_compl.mem_nhds hout))
    intro p hp
    have hp' : p ∈ cut := Metric.ball_subset_closedBall hp.1
    rw [← C.iUnion_materialFace] at hp'
    obtain ⟨m,hh⟩ := mem_iUnion.mp hp'
    by_cases hq : m ∈ Q
    · exact hm m hq hh
    exact (hp.2 (mem_iUnion₂.mpr ⟨m,hq,hh⟩)).elim
  exact hin i hi (mem_image_of_mem _ hint)

include B in
private theorem euler_bound_excluding_clopen [Finite EI] [Finite EB]
    [Finite (ConnectedComponents ↥(cut))] (hr : 0 ≤ r)
    (h : ∀ Z : Set M, Z.Nonempty → IsCompact Z → IsOpen Z → Z ⊆ cut → False) :
    materialEulerCharacteristic ↥(cut) ≤ (Nat.card (ConnectedComponents ↥(cut)) : ℤ) := by
  apply euler_le_of_free C B hr
  intro T hT Q hQ
  by_contra! hop
  apply h ((faces) Q)
  · obtain ⟨i,hi⟩ := hQ
    exact ⟨_,mem_iUnion₂.mpr ⟨i,hi,_,referenceTriangleCorner_mem 0,rfl⟩⟩
  · exact (Set.toFinite _).isCompact_biUnion fun i _ ↦ face_compact C i
  · apply closed_face_union_open C B Q
    intro i hi j
    obtain ⟨u,hu,l,he,hne⟩ := hop i hi j
    exact ⟨u,hu,l,by rwa [← hT,← hT],hne⟩
  rw [← C.iUnion_materialFace]
  exact fun _ hx ↦ (mem_iUnion₂.mp hx).elim fun i hi ↦ mem_iUnion.mpr ⟨i,hi.choose_spec⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
