module

public import LeanGeometry.Ilmanen1995.MaterialCutOpenInterior
public import LeanGeometry.Ilmanen1995.MaterialCutOpenFiniteGluing
public import LeanGeometry.Ilmanen1995.MaterialSlitBankBasisGerms
public import LeanGeometry.Ilmanen1995.RegularBallFinalFaces
public import LeanGeometry.Ilmanen1995.RegularBallCrossingBankBasis
public import LeanGeometry.Ilmanen1995.RegularBallOriginalBankBasis

/-! # The compact cut-open faces of an actual regular material ball -/

namespace LeanGeometry.Ilmanen1995

open Function Set Topology
open scoped ContDiff

local notation "Plane" => ℝ × ℝ

namespace RegularBallCoordinateArrangement

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

/-- At every physical point of the closure of an actual final face, a finite
centered family is produced by the same cut geometry. Its labels persist
under shrinking. This includes interior points, original edge points,
original crossings, and internal slits. -/
public theorem exists_centered_finalFace_banks (hr : 0 ≤ r)
    (hC2 : ∀ i j, ContDiffOn ℝ 2 (D.score i ∘ S.inverse j) (S.charts j).target)
    (F : MaterialFaceSlitFamily U)
    (j : ConnectedComponents ↥U → ℕ)
    (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
    (hMin : ∀ f, PlanarCrosscutChainMinimizing
      (F.chart f '' connectedComponentIn U (F.representative f).val) (F.cuts f))
    (f : ConnectedComponents ↥U) {x : M} (hx : x ∈ closure (F.finalFace f)) :
    ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.finalFace f) x ι) := by
  classical
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hFace : IsOpen (F.finalFace f) := hU.connectedComponentIn.sdiff
    (isClosed_iUnion_of_finite fun k ↦ F.isClosed_closed_path ⟨f,k⟩)
  by_cases hp : x ∈ F.finalFace f
  · exact ⟨Unit,inferInstance,⟨MaterialCenteredBankFamily.ofInterior hFace hp⟩⟩
  have hFront : x ∈ frontier (F.finalFace f) := hFace.frontier_eq.symm ▸ ⟨hx,hp⟩
  rcases D.frontier_finalFace_cases hr F f hFront with ⟨hxC,_⟩ | ⟨hxC,k,hk,_⟩
  · rcases D.active_scores_of_mem_face_frontier hr hxC with ⟨i,hi,hOnly⟩ | ⟨i,k,hik,hi,hk,_⟩
    · let ι := if x ∈ F.closedFaceSlits f then Bool else Unit
      have hι : Finite ι := by
        dsimp [ι]
        split <;> infer_instance
      exact ⟨ι,hι,D.exists_centered_finalFace_banks_of_one_active_score hr hC2 F f
        (j f) (hCharts f) (hMin f) (frontier_subset_closure hxC) i hi hOnly⟩
    · obtain ⟨P⟩ := D.exists_finalCrossingPatch hr F j hCharts hMin
        (by decide : (2 : ℕ∞ω) ≠ 0) hC2 hik hi hk
      exact ⟨P.CrossingBankLabel f,inferInstance,⟨P.centeredCrossingBanks f
        (P.crossing.radius / 2) (half_pos P.crossing.radius_pos) (half_lt_self P.crossing.radius_pos)⟩⟩
  · obtain ⟨m,_,hB⟩ := F.exists_centered_finalFace_banks_of_mem_internal_slit hU f hxC k
      (image_mono Ioo_subset_Icc_self hk)
    exact ⟨Fin m,inferInstance,hB⟩

omit [T2Space M] in
/-- Properness of the immersion retains the physical closure of
every chosen final face as a compact subset of the closed ball slice. -/
public theorem isCompact_closure_finalFace (F : MaterialFaceSlitFamily U) (f : ConnectedComponents ↥U) :
    IsCompact (closure (F.finalFace f)) := by
  have hK : IsCompact (S.position ⁻¹' Metric.closedBall y r) :=
    S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hClosed : IsClosed (S.position ⁻¹' Metric.closedBall y r) :=
    Metric.isClosed_closedBall.preimage S.proper.continuous
  have hSub : F.finalFace f ⊆ S.position ⁻¹' Metric.closedBall y r :=
    sdiff_subset.trans ((connectedComponentIn_subset _ _).trans
      (sdiff_subset.trans (preimage_mono Metric.ball_subset_closedBall)))
  exact hK.of_isClosed_subset isClosed_closure (hClosed.closure_subset_iff.mpr hSub)

end RegularBallCoordinateArrangement

/-- A fixed regular material radius produces compact Hausdorff cut-open
faces and their proper surjective material projections. The fiber at each
point is indexed by the genuine centered finite material banks there.
The cut graph and its local patches are constructed from the regular radius. -/
public theorem ProperImmersedSurfaceSlice.exists_compact_cutOpen_final_faces
    {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0) :
    ∃ (D : RegularBallCoordinateArrangement S y r)
      (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)),
      ∀ f, let A := F.finalFace f
      CompactSpace (MaterialCutOpen A) ∧ T2Space (MaterialCutOpen A) ∧
      IsProperMap (MaterialCutOpen.project : MaterialCutOpen A → ↥(closure A)) ∧
      Surjective (MaterialCutOpen.project : MaterialCutOpen A → ↥(closure A)) ∧
      (∀ x : ↥(closure A), ∃ ι : Type, Finite ι ∧
        ∃ (B : MaterialCenteredBankFamily A x.val ι)
          (e : ι ≃ {p : MaterialCutOpen A // p.project = x}),
          ∀ i, (e i).val = ⟨x,MaterialBankGerm.ofBank B i⟩) ∧
      (∃ inside : A → MaterialCutOpen A, IsOpenEmbedding inside ∧ DenseRange inside ∧
        ∀ x, (inside x).project.val = x.val) ∧
      ∃ C : MaterialCutOpen.FiniteBankCover A, Finite C.Label ∧
        (∀ l : C.Label, IsCompact (C.patch l)) ∧ CompactSpace C.PatchPoint ∧
        ∃ e : Quotient C.gluingSetoid ≃ₜ MaterialCutOpen A,
          ∀ p : C.PatchPoint, e (Quotient.mk C.gluingSetoid p) = C.includePoint p := by
  obtain ⟨D,hC2,_,F,j,hCharts,hMin,_⟩ := S.exists_material_slits_with_regular_original_endpoints y hr hReg
  refine ⟨D,F,?_⟩
  intro f A
  have hLocal (x : ↥(closure A)) : ∃ ι : Type, Finite ι ∧
      Nonempty (MaterialCenteredBankFamily A x.val ι) :=
    D.exists_centered_finalFace_banks hr hC2 F (D.chartIndex ∘ j) hCharts hMin f x.property
  refine ⟨MaterialCutOpen.compactSpace (D.isCompact_closure_finalFace F f) hLocal,
    MaterialCutOpen.t2Space,MaterialCutOpen.isProperMap_project hLocal,
    MaterialCutOpen.surjective_project (fun x ↦ ?_),?_,?_,
    MaterialCutOpen.exists_finite_bank_gluing (D.isCompact_closure_finalFace F f) hLocal⟩
  · obtain ⟨ι,_,hB⟩ := hLocal x
    exact ⟨ι,hB⟩
  · intro x
    obtain ⟨ι,hι,⟨B⟩⟩ := hLocal x
    exact ⟨ι,hι,B,(MaterialCutOpen.projectFiberEquivBank x B).symm,
      MaterialCutOpen.projectFiberEquivBank_symm_apply x B⟩
  · let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
    have hU : IsOpen (S.position ⁻¹' Metric.ball y r \ D.graph) :=
      (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
    have hA : IsOpen A := hU.connectedComponentIn.sdiff
      (isClosed_iUnion_of_finite fun k ↦ F.isClosed_closed_path ⟨f,k⟩)
    exact ⟨MaterialCutOpen.ofInterior hA,MaterialCutOpen.isOpenEmbedding_ofInterior hA,
      MaterialCutOpen.denseRange_ofInterior hA,fun _ ↦ rfl⟩

end LeanGeometry.Ilmanen1995
