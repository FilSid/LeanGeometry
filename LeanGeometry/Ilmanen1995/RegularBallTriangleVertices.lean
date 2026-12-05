module

public import LeanGeometry.Ilmanen1995.RegularBallIndexedClosedCut
public import LeanGeometry.Ilmanen1995.UnorientedMaterialAtlasVertexAngles
import Mathlib.Tactic.FinCases

/-! # The true material vertex fibers and their regular boundary germs -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Filter Function Set Topology
open scoped ContDiff unitInterval

local notation "Plane" => ℝ × ℝ
local notation "Δ" => standardCoordinateTriangle
local notation "R" => referenceTriangleCorner

variable {M E A : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

private theorem corner_mem (j : Fin 3) : R j ∈ Δ := by
  fin_cases j <;> norm_num [referenceTriangleCorner,standardCoordinateTriangle]

/-- The material point shared by the two consecutive sides of a triangle. -/
@[expose] public def IndexedRegularBallCut.cornerPoint (c : C.Triangle × Fin 3) : M :=
  C.materialFace c.1 (R (c.2+1))

/-- Interior labels are actual material corner points inside the open ball. -/
@[expose] public def IndexedRegularBallCut.InteriorVertex :=
  {x : M // x ∈ range C.cornerPoint ∧ x ∈ S.position ⁻¹' Metric.ball y r}

/-- Boundary labels are actual material corner points on the sphere. -/
@[expose] public def IndexedRegularBallCut.BoundaryVertex :=
  {x : M // x ∈ range C.cornerPoint ∧ x ∈ S.position ⁻¹' Metric.sphere y r}

omit [T2Space M] in
private theorem materialBall_iff_score_neg (hr : 0 ≤ r) (x : M) :
    x ∈ S.position ⁻¹' Metric.ball y r ↔ D.score none x < 0 := by
  change dist (S.position x) y < r ↔ D.score none x < 0
  rw [D.boundary_score,sub_lt_zero,← dist_eq_norm,sq_lt_sq₀ dist_nonneg hr]

omit [T2Space M] in
private theorem materialClosedBall_iff_score_nonpos (hr : 0 ≤ r) (x : M) :
    x ∈ S.position ⁻¹' Metric.closedBall y r ↔ D.score none x ≤ 0 := by
  change dist (S.position x) y ≤ r ↔ D.score none x ≤ 0
  rw [D.boundary_score,sub_nonpos,← dist_eq_norm,sq_le_sq₀ dist_nonneg hr]

omit [T2Space M] in
private theorem materialSphere_iff_score_zero (hr : 0 ≤ r) (x : M) :
    x ∈ S.position ⁻¹' Metric.sphere y r ↔ D.score none x = 0 := by
  change dist (S.position x) y = r ↔ D.score none x = 0
  rw [D.boundary_score,sub_eq_zero,← dist_eq_norm,sq_eq_sq₀ dist_nonneg hr]

omit [T2Space M] in
/-- Every physical triangle corner is inside the closed cut. -/
public theorem IndexedRegularBallCut.cornerPoint_mem_closedBall (c : C.Triangle × Fin 3) :
    C.cornerPoint c ∈ S.position ⁻¹' Metric.closedBall y r := by
  rw [← C.iUnion_materialFace]
  exact mem_iUnion.mpr ⟨c.1,mem_image_of_mem _ (corner_mem (c.2+1))⟩

/-- Every incidence identifies its unique physical material vertex,
retaining the open/closed ball distinction at the regular boundary. -/
public noncomputable def IndexedRegularBallCut.cornerLabel
    (hr : 0 ≤ r) (c : C.Triangle × Fin 3) : C.InteriorVertex ⊕ C.BoundaryVertex := by
  classical
  by_cases hm : C.cornerPoint c ∈ S.position ⁻¹' Metric.ball y r
  · exact .inl ⟨C.cornerPoint c,mem_range_self c,hm⟩
  · have hn := (materialClosedBall_iff_score_nonpos (D := D) hr _).mp
      (C.cornerPoint_mem_closedBall c)
    have he := (not_lt.mp (fun h ↦ hm ((materialBall_iff_score_neg (D := D) hr _).mpr h))).antisymm hn
    exact .inr ⟨C.cornerPoint c,mem_range_self c,(materialSphere_iff_score_zero (D := D) hr _).mpr he.symm⟩

/-- Forget the tag and keep the material point of an actual vertex. -/
@[expose] public def IndexedRegularBallCut.vertexPoint : C.InteriorVertex ⊕ C.BoundaryVertex → M :=
  Sum.elim Subtype.val Subtype.val

omit [T2Space M] in
/-- Corner fibers are exactly fibers of equality in the material
surface, with the sphere vertices separate from all interior vertices. -/
public theorem IndexedRegularBallCut.vertexPoint_injective : Injective C.vertexPoint := by
  rintro (⟨x,hx⟩ | ⟨x,hx⟩) (⟨z,hz⟩ | ⟨z,hz⟩) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change x = z at h
    subst z
    exact ((ne_of_lt hx.2) hz.2).elim
  · change x = z at h
    subst z
    exact ((ne_of_lt hz.2) hx.2).elim
  · exact congrArg Sum.inr (Subtype.ext h)

omit [T2Space M] in
public theorem IndexedRegularBallCut.vertexPoint_cornerLabel
    (hr : 0 ≤ r) (c : C.Triangle × Fin 3) :
    C.vertexPoint (C.cornerLabel hr c) = C.cornerPoint c := by
  classical
  unfold IndexedRegularBallCut.cornerLabel
  split <;> rfl

omit [T2Space M] in
set_option maxHeartbeats 950000 in
/-- Produce the actual vertex neighborhood data needed for the
unoriented angle sums from geometric conformity of triangle corners.
Interior neighborhoods and the regular sphere half-space germ come
from the closed material cut and the original radial score. -/
public theorem IndexedRegularBallCut.exists_materialAtlasVertexNeighborhoods (hr : 0 ≤ r)
    (incident : ∀ v i, C.vertexPoint v ∈ C.materialFace i '' Δ →
      ∃ j, C.materialFace i (R j) = C.vertexPoint v) :
    Nonempty (MaterialAtlasVertexNeighborhoods S.charts C.materialFace (C.cornerLabel hr)) := by
  classical
  let j v := Classical.choose (S.cover (C.vertexPoint v))
  have hj v : C.vertexPoint v ∈ (S.charts (j v)).source :=
    Classical.choose_spec (S.cover (C.vertexPoint v))
  refine ⟨⟨C.vertexPoint,C.vertexPoint_injective,j,hj,?_,incident,?_,?_⟩⟩
  · intro c
    exact (C.vertexPoint_cornerLabel hr c).symm
  · intro v
    let a := S.charts (j (.inl v))
    have hx : a (C.vertexPoint (.inl v)) ∈ a.target := a.map_source (hj (.inl v))
    have hmem : a.symm (a (C.vertexPoint (.inl v))) ∈ S.position ⁻¹' Metric.ball y r := by
      rw [a.left_inv (hj (.inl v))]
      exact v.property.2
    have hNear := (a.symm.continuousOn.continuousAt (a.open_target.mem_nhds hx)).eventually_mem
      ((Metric.isOpen_ball.preimage S.proper.continuous).mem_nhds hmem)
    exact hNear.mono fun z hz ↦ C.iUnion_materialFace.symm ▸
      (preimage_mono Metric.ball_subset_closedBall hz)
  · intro v
    let x := C.vertexPoint (.inr v)
    let a := S.charts (j (.inr v))
    let g := D.score none ∘ S.inverse (j (.inr v))
    let L := fderiv ℝ g (a x)
    have hx : a x ∈ a.target := a.map_source (hj (.inr v))
    have hZ : D.score none x = 0 :=
      (materialSphere_iff_score_zero (D := D) hr _).mp v.property.2
    have hg : HasFDerivAt g L (a x) := (((D.smooth_score none _).contDiffAt
      (a.open_target.mem_nhds hx)).differentiableAt_one).hasFDerivAt
    refine ⟨-g,-L,hg.neg,?_,neg_ne_zero.mpr (D.regular _ _ (hj (.inr v)) none hZ),?_⟩
    · change -D.score none (S.inverse (j (.inr v)) (a x)) = 0
      rw [S.inverse_eq _ hx,a.left_inv (hj (.inr v)),hZ,neg_zero]
    · filter_upwards [a.open_target.eventually_mem hx] with z hz
      rw [C.iUnion_materialFace,materialClosedBall_iff_score_nonpos (D := D) hr]
      change D.score none (a.symm z) ≤ 0 ↔ 0 ≤ -D.score none (S.inverse (j (.inr v)) z)
      rw [S.inverse_eq _ hz,neg_nonneg]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
