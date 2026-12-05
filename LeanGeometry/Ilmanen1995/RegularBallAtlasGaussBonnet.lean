module

public import LeanGeometry.Ilmanen1995.RegularBallMaterialInteriors
import LeanGeometry.Ilmanen1995.RegularBallMixedMaterialInteriors
import LeanGeometry.Ilmanen1995.RegularBallCorePanelInteriorDisjoint
import LeanGeometry.Ilmanen1995.RegularBallCoreTriangleInteriors
public import LeanGeometry.Ilmanen1995.UnorientedNativeAtlasGaussBonnet
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Using the actual regular cut in the native Gauss–Bonnet formula -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function InnerProductGeometry MeasureTheory Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "J" => Icc (0 : ℝ) 1

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

omit [T2Space M] in
/-- In the material atlas the actual center fan and strip triangles have
pairwise disjoint open images, also when different faces share a slit. -/
public theorem IndexedRegularBallCut.disjoint_materialInteriors :
    Pairwise (Disjoint on fun i ↦ C.materialFace i '' interior Δ) := by
  refine C.disjoint_materialInteriors_of_mixed_lifted_interiors (fun f ↦ ?_)
  let τ := C.pieces f
  have hm (j : τ.Core) (p : d.Panel f × Fin 2) :
      Disjoint (interior (range (τ.lift (.inl j)))) (interior (range (τ.lift (.inr p)))) :=
    (d.disjoint_core_panelTriangle_interiors f (fun q ↦ τ.lift (.inl q))
      (fun i v ↦ τ.lift (.inr (i,v))) τ.coreCover τ.panelCover j p.1 p.2).mono_right interior_subset
  rintro (j|p) (k|q) hne
  · exact Or.inr (τ.disjoint_liftedCore_interiors (fun h ↦ hne (congrArg Sum.inl h)))
  · exact Or.inl (hm j q)
  · exact Or.inl (hm k p).symm
  · exact Or.inl (τ.panelInteriors (fun h ↦ hne (congrArg Sum.inr h)))


omit [T2Space M] in
/-- The interior budget for atlas integration is the original open
material ball. The regular sphere can occur only in triangle frontiers. -/
public theorem IndexedRegularBallCut.closedCut_sdiff_openBall_subset_triangle_frontiers :
    (⋃ i : C.Triangle, C.materialFace i '' Δ) \ (S.position ⁻¹' Metric.ball y r) ⊆
      ⋃ i : C.Triangle, C.materialFace i '' frontier Δ := by
  rintro x ⟨hx,hxb⟩
  have hxCut := C.iUnion_materialFace ▸ hx
  have hxr : dist (S.position x) y = r := hxCut.antisymm (le_of_not_gt hxb)
  have hZero : D.score none x = 0 := by
    rw [D.boundary_score,← dist_eq_norm,hxr,sub_self]
  obtain ⟨i,z,hz,hzx⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,z,(mem_frontier_iff_notMem_interior hz).mpr ?_,hzx⟩
  intro hzInterior
  let W := C.materialFace i '' interior Δ
  have hWopen : IsOpen W := C.isOpen_materialFace_image_interior i
  have hxW : x ∈ W := ⟨z,hzInterior,hzx⟩
  have hW : W ⊆ S.position ⁻¹' Metric.closedBall y r := by
    rw [← C.iUnion_materialFace]
    exact (image_mono interior_subset).trans (subset_iUnion (fun i : C.Triangle ↦ C.materialFace i '' Δ) i)
  obtain ⟨j,hjx⟩ := S.cover x
  let a := S.charts j
  let g := D.score none ∘ S.inverse j
  have hTarget : a x ∈ a.target := a.map_source hjx
  have hZg : g (a x) = 0 := by
    change D.score none (S.inverse j (a x)) = 0
    rw [S.inverse_eq j hTarget,a.left_inv hjx,hZero]
  have hNear : ∀ᶠ u in 𝓝 (a x), a.symm u ∈ W := by
    apply (a.symm.continuousOn.continuousAt (a.open_target.mem_nhds hTarget)).eventually_mem
    rw [a.left_inv hjx]
    exact hWopen.mem_nhds hxW
  have hMax : IsLocalMax g (a x) := by
    filter_upwards [hNear,a.open_target.eventually_mem hTarget] with u hu hUt
    have hBound : dist (S.position (a.symm u)) y ≤ r := hW hu
    have hSq : dist (S.position (a.symm u)) y ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hBound 2
    show D.score none (S.inverse j u) ≤ g (a x)
    rw [S.inverse_eq j hUt,D.boundary_score,← dist_eq_norm,hZg,sub_nonpos]
    exact hSq
  exact D.regular j x hjx none hZero hMax.fderiv_eq_zero

public instance IndexedRegularBallCut.finiteInteriorVertex : Finite C.InteriorVertex := by
  have h := (finite_range C.cornerPoint).to_subtype
  exact Finite.of_injective (fun v : C.InteriorVertex ↦ (⟨v.val,v.property.1⟩ : range C.cornerPoint))
    fun _ _ h ↦ Subtype.ext (congrArg (fun v : range C.cornerPoint ↦ v.val) h)

public instance IndexedRegularBallCut.finiteBoundaryVertex : Finite C.BoundaryVertex := by
  have h := (finite_range C.cornerPoint).to_subtype
  exact Finite.of_injective (fun v : C.BoundaryVertex ↦ (⟨v.val,v.property.1⟩ : range C.cornerPoint))
    fun _ _ h ↦ Subtype.ext (congrArg (fun v : range C.cornerPoint ↦ v.val) h)

/-- The induced numerical angles of the actual common triangle index. -/
@[expose] public noncomputable def IndexedRegularBallCut.cornerAngle (c : C.Triangle × Fin 3) : ℝ :=
  let edge (e : C.Triangle × Fin 3) := (S.position ∘ C.materialFace e.1) ∘ coordinateTriangleEdge e.2
  angle (-(deriv (edge c) 1)) (deriv (edge (c.1,c.2+1)) 0)

set_option maxHeartbeats 1500000 in
/-- The real angle sums of the actual material triangles follow from
compatibility of their physical corner incidences. -/
public theorem IndexedRegularBallCut.cornerAngleSums (hr : 0 ≤ r)
    (incident : ∀ v i, C.vertexPoint v ∈ C.materialFace i '' Δ →
      ∃ j, C.materialFace i (referenceTriangleCorner j) = C.vertexPoint v) :
    let _ := Fintype.ofFinite C.Triangle
    (∀ v : C.InteriorVertex, vertexAngleSum (C.cornerLabel hr) C.cornerAngle (.inl v) = 2 * Real.pi) ∧
    (∀ v : C.BoundaryVertex, vertexAngleSum (C.cornerLabel hr) C.cornerAngle (.inr v) = Real.pi) := by
  classical
  intro hFT
  obtain ⟨ν⟩ := C.exists_materialAtlasVertexNeighborhoods hr incident
  have hMap (i : C.Triangle) : MapsTo (C.coordinates i) Δ (S.charts (C.idx i.1)).target :=
    C.in_target i.1 i.2
  have ha := S.vertexAngleSums_of_unoriented_material_atlas_neighborhoods
    (T := C.Triangle) (VI := C.InteriorVertex) (VB := C.BoundaryVertex)
    (fun i ↦ C.idx i.1) C.coordinates
    (fun i ↦ (C.pieces i.1).smooth i.2) (fun i ↦ (C.pieces i.1).injOn i.2)
    (fun i ↦ (C.pieces i.1).rank i.2) hMap C.disjoint_materialInteriors (C.cornerLabel hr) ν
  unfold IndexedRegularBallCut.cornerAngle
  simpa only [IndexedRegularBallCut.materialFace,Function.comp_assoc] using ha

set_option maxHeartbeats 1000000 in
/-- The native atlas Gauss–Bonnet formula on the actual open ball,
conditional on geometric conformity of the vertices, boundary indexing
and the exact common edge paths. Its Euler term is the finite mesh count. -/
public theorem IndexedRegularBallCut.integral_gaussianCurvature_add_edges [BorelSpace M]
    [FiniteDimensional ℝ E] {EI EB : Type*} [Fintype EI] [Fintype EB]
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (incident : ∀ v i, C.vertexPoint v ∈ C.materialFace i '' Δ →
      ∃ j, C.materialFace i (referenceTriangleCorner j) = C.vertexPoint v)
    (sides : C.Triangle × Fin 3 ≃ (EI × Fin 2) ⊕ EB)
    (tail : EB → C.BoundaryVertex) (hTail : ∀ v, ∃! e, tail e = v) :
    let edge (c : C.Triangle × Fin 3) := C.materialFace c.1 ∘ coordinateTriangleEdge c.2
    let normal (c : C.Triangle × Fin 3) :=
      planarImmersionPathConormal (S.position ∘ C.materialFace c.1) (coordinateTriangleEdge c.2)
    (∀ e : EI, ∃ rev : Bool, ∀ t : I,
      let a := sides.symm (.inl (e,0))
      let b := sides.symm (.inl (e,1))
      C.materialFace a.1 (closedCoordinateTriangleSide a.2 t).val =
        C.materialFace b.1 (closedCoordinateTriangleSide b.2 (shoreParameter rev t)).val) →
    (∫ x in S.position ⁻¹' Metric.ball y r, S.gaussianCurvature x ∂S.area) +
      (∑ e : EB, ∫ s in (0 : ℝ)..1,
        signedGeodesicEdgeDensity (S.position ∘ edge (sides.symm (.inr e)))
          (normal (sides.symm (.inr e))) s) =
      2 * Real.pi * ((Nat.card C.InteriorVertex : ℝ) + Nat.card C.BoundaryVertex -
        Fintype.card EI - Fintype.card EB + Nat.card C.Triangle) := by
  classical
  let _ := Fintype.ofFinite C.Triangle
  let _ := Fintype.ofFinite C.InteriorVertex
  let _ := Fintype.ofFinite C.BoundaryVertex
  intro edge normal hSeam
  have hX (i : C.Triangle) : ∃ U : Set Plane, IsOpen U ∧ C.coordinates i '' Δ ⊆ U ∧
      U ⊆ (S.charts (C.idx i.1)).target ∧ ContDiffOn ℝ 3 (S.position ∘ S.inverse (C.idx i.1)) U :=
    ⟨_,(S.charts (C.idx i.1)).open_target,image_subset_iff.mpr (C.in_target i.1 i.2),
      Subset.rfl,hSmooth _⟩
  have hCut : S.position ⁻¹' Metric.ball y r ⊆ ⋃ i, C.materialFace i '' Δ :=
    C.iUnion_materialFace.symm ▸ preimage_mono Metric.ball_subset_closedBall
  have hEqSeam (e : EI) :
      let a := sides.symm (.inl (e,0))
      let b := sides.symm (.inl (e,1))
      EqOn (edge b) (edge a) J ∨ EqOn (edge b) (fun t ↦ edge a (1-t)) J := by
    intro a b
    obtain ⟨rev,hrev⟩ := hSeam e
    cases rev
    · left
      intro t ht
      exact (hrev ⟨t,ht⟩).symm
    · right
      intro t ht
      have hh := (hrev (unitInterval.symm ⟨t,ht⟩)).symm
      simp only [shoreParameter,ite_true,unitInterval.symm_symm] at hh
      change C.materialFace b.1 (coordinateTriangleEdge b.2 t) =
        C.materialFace a.1 (coordinateTriangleEdge a.2 (1-t))
      exact hh
  obtain ⟨hInt,hBd⟩ := C.cornerAngleSums hr incident
  have h := S.integral_gaussianCurvature_add_boundary_of_unoriented_local_atlas_faces
    (fun i : C.Triangle ↦ C.idx i.1) C.coordinates (fun i ↦ (C.pieces i.1).smooth i.2)
    (fun i ↦ (C.pieces i.1).injOn i.2) (fun i ↦ (C.pieces i.1).rank i.2) hX C.disjoint_materialInteriors _ hCut
    C.closedCut_sdiff_openBall_subset_triangle_frontiers sides tail hTail (C.cornerLabel hr)
    hEqSeam hInt hBd
  simpa only [Nat.card_eq_fintype_card,edge,normal,IndexedRegularBallCut.materialFace,
    Function.comp_assoc] using h

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
