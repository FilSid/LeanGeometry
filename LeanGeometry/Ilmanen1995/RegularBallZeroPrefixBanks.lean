module

public import LeanGeometry.Ilmanen1995.CutOpenBoundaryComplement
public import LeanGeometry.Ilmanen1995.RegularBallFaceSectors
import Mathlib.Analysis.Convex.Topology

/-! # The single material bank of an original regular-ball face

Before inserting any slit, the sign of each score is fixed on the whole
chosen connected face. At an original crossing it occupies one
quadrant. This singles out a unique visit to every frontier point.
-/

@[expose] public section

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped Topology

private theorem centered_singleBank_of_convex_coordinate_window
    {M : Type*} [TopologicalSpace M] {A : Set M} {x : M}
    (hA : IsOpen A) (hx : x ∈ closure A)
    (e : OpenPartialHomeomorph M (ℝ × ℝ)) (hxS : x ∈ e.source)
    {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) (hQT : Q ⊆ e.target)
    (hEq : A ∩ e.source = e.symm '' Q) :
    Nonempty (MaterialCenteredBankFamily A x Unit) := by
  have hNonempty : (e.symm '' Q).Nonempty := by
    obtain ⟨z,hzS,hzA⟩ := mem_closure_iff.mp hx e.source e.open_source hxS
    exact ⟨z, hEq ▸ ⟨hzA,hzS⟩⟩
  have hPre : IsPreconnected (e.symm '' Q) :=
    hQ.isPreconnected.image _ (e.continuousOn_symm.mono hQT)
  refine ⟨⟨⟨e.source,e.open_source,hxS,fun _ ↦ e.symm '' Q,fun _ ↦
    hEq ▸ hA.inter e.open_source,fun _ ↦ ⟨hNonempty,hPre⟩,?_ ,?_⟩,?_ ,?_⟩⟩
  · intro i j hn
    exact (hn (Subsingleton.elim i j)).elim
  · rw [iUnion_const,← hEq,inter_comm]
  · intro _
    change x ∈ closure (e.symm '' Q)
    rw [← hEq,inter_comm]
    exact e.open_source.inter_closure ⟨hxS,hx⟩
  · intro W hW hxW
    let Ω := e.target ∩ e.symm ⁻¹' W
    have hΩ : IsOpen Ω := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    have hxΩ : e x ∈ Ω := ⟨e.map_source hxS,by change e.symm (e x) ∈ W; rwa [e.left_inv hxS]⟩
    obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp hΩ (e x) hxΩ
    let R := Metric.ball (e x) r
    let V := e.symm '' R
    have hRT : R ⊆ e.target := hrΩ.trans inter_subset_left
    have hV : IsOpen V := e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hRT
    have hxV : x ∈ V := ⟨e x,Metric.mem_ball_self hr,e.left_inv hxS⟩
    have hVW : V ⊆ W ∩ e.source := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hrΩ hz).2,e.map_target (hRT hz)⟩
    refine ⟨V,hV,hxV,hVW,fun _ ↦ ?_⟩
    have hVE : V ∩ e.symm '' Q = e.symm '' (R ∩ Q) :=
      (e.symm.injOn.image_inter hRT hQT).symm
    obtain ⟨z,hzV,hzA⟩ := mem_closure_iff.mp hx V hV hxV
    have hzB : z ∈ e.symm '' Q := hEq ▸ (show z ∈ A ∩ e.source from ⟨hzA,(hVW hzV).2⟩)
    refine ⟨⟨z,hzV,hzB⟩,?_⟩
    rw [hVE]
    exact ((convex_ball (e x) r).inter hQ).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hRT))

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

private theorem convex_scoreSectorHalf_for_bank (b ε : ℝ) :
    Convex ℝ (scoreSectorHalf b ε) := by
  refine (convex_Ioo _ _).inter ?_
  convert (convex_Ioi (0 : ℝ)).linear_preimage (ε • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) using 1
  ext t
  simp [smul_eq_mul]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The zero-prefix face has exactly one germ at every point of its
closure, including genuine crossings of two original score levels. -/
theorem exists_single_centered_zeroPrefix_bank (hr : 0 ≤ r) {seed x : M}
    (hseed : seed ∈ U) (hx : x ∈ closure (connectedComponentIn U seed)) :
    Nonempty (MaterialCenteredBankFamily (connectedComponentIn U seed) x Unit) := by
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ℝ × ℝ) M
  let C := connectedComponentIn U seed
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen C := hU.connectedComponentIn
  by_cases hxC : x ∈ C
  · exact ⟨MaterialCenteredBankFamily.ofInterior hC hxC⟩
  have hxFront : x ∈ frontier C := hC.frontier_eq.symm ▸ ⟨hx,hxC⟩
  rcases D.active_scores_of_mem_face_frontier hr hxFront with ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
  · obtain ⟨e,b,_,hxS,_,hT,_,_,hEq⟩ := D.exists_one_active_score_sector hr hseed hx i hi hOnly
    exact centered_singleBank_of_convex_coordinate_window hC hx e hxS
      ((convex_scoreSectorHalf_for_bank _ _).prod (convex_Ioo _ _))
      (hT.symm ▸ prod_mono_left inter_subset_left) hEq
  · obtain ⟨e,b,_,hxS,_,hT,_,_,_,hEq⟩ := D.exists_two_active_score_sector hr hseed hx i k hik hi hk
    exact centered_singleBank_of_convex_coordinate_window hC hx e hxS
      ((convex_scoreSectorHalf_for_bank _ _).prod (convex_scoreSectorHalf_for_bank _ _))
      (hT.symm ▸ prod_mono inter_subset_left inter_subset_left) hEq

/-- There is no identification of different visits at zero prefix:
the actual cut-open projection, restricted to the boundary, is a
homeomorphism to the original material frontier. -/
theorem exists_zeroPrefix_boundary_projection_homeomorph (hr : 0 ≤ r) {seed : M}
    (hseed : seed ∈ U) :
    let C := connectedComponentIn U seed
    ∃ H : ↥(MaterialCutOpen.boundary C) ≃ₜ ↥(frontier C),
      ∀ z, H z = MaterialCutOpen.projectBoundary z := by
  intro C
  have hKC : IsCompact (closure C) := by
    have hB := S.proper.isCompact_preimage (isCompact_closedBall y r)
    exact hB.of_isClosed_subset isClosed_closure
      (closure_minimal ((connectedComponentIn_subset U seed).trans
        (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall)))
        (Metric.isClosed_closedBall.preimage S.proper.continuous))
  have hBank (x : ↥(closure C)) := D.exists_single_centered_zeroPrefix_bank hr hseed x.property
  have hLocal (x : ↥(closure C)) : ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily C x.val ι) := ⟨Unit,inferInstance,hBank x⟩
  let _ := MaterialCutOpen.compactSpace hKC hLocal
  let _ : CompactSpace ↥(MaterialCutOpen.boundary C) :=
    isCompact_iff_compactSpace.mp MaterialCutOpen.isCompact_boundary
  have hSurj : Surjective (MaterialCutOpen.projectBoundary :
      ↥(MaterialCutOpen.boundary C) → ↥(frontier C)) :=
    MaterialCutOpen.surjective_projectBoundary (MaterialCutOpen.surjective_project
      (fun x ↦ ⟨Unit,hBank x⟩))
  have hInj : Injective (MaterialCutOpen.projectBoundary :
      ↥(MaterialCutOpen.boundary C) → ↥(frontier C)) := by
    intro z w he
    let x := MaterialCutOpen.projectBoundary w
    obtain ⟨B⟩ := hBank ⟨x.val,frontier_subset_closure x.property⟩
    let H := MaterialCutOpen.projectBoundaryFiberEquivBank x B
    exact congrArg Subtype.val (H.injective
      (show H ⟨z,he⟩ = H ⟨w,rfl⟩ from Subsingleton.elim _ _))
  exact ⟨(MaterialCutOpen.continuous_projectBoundary.isClosedEmbedding hInj).isEmbedding.toHomeomorphOfSurjective
    hSurj,fun _ ↦ rfl⟩

end RegularBallCoordinateArrangement
end LeanGeometry.Ilmanen1995
