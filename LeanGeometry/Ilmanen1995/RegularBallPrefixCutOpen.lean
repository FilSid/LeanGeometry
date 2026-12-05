module

public import LeanGeometry.Ilmanen1995.MaterialPrefixInternalBanks
public import LeanGeometry.Ilmanen1995.RegularBallPrefixOriginalBanks
public import LeanGeometry.Ilmanen1995.MaterialCutOpenRefinement
public import LeanGeometry.Ilmanen1995.MaterialPrefixFaceFrontier

/-! # Actual compact cut-open faces at all depths of a regular cut chain -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set Topology
open scoped ContDiff Topology

namespace RegularBallCoordinateArrangement

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M] [MeasurableSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  (D : RegularBallCoordinateArrangement S y r)

local notation "U" => S.position ⁻¹' Metric.ball y r \ D.graph

variable (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
  (j : ConnectedComponents ↥(S.position ⁻¹' Metric.ball y r \ D.graph) → ℕ)
  (hCharts : ∀ f, F.chart f = materialComplexChart (S.charts (j f)))
  (hMin : ∀ f, PlanarCrosscutChainMinimizing
    (F.chart f '' connectedComponentIn (S.position ⁻¹' Metric.ball y r \ D.graph)
      (F.representative f).val) (F.cuts f))

include j hCharts hMin in
set_option maxHeartbeats 1000000 in
/-- Every physical point of the closure of every actual prefix has a
finite centered family. At an internal point the chart retains only
the angular rays of slits already in that prefix. -/
public theorem exists_centered_prefixFace_banks (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (f : ConnectedComponents ↥U) (depth : ℕ) {x : M} (hx : x ∈ closure (F.prefixFace f depth)) :
    ∃ ι : Type, Finite ι ∧ Nonempty (MaterialCenteredBankFamily (F.prefixFace f depth) x ι) := by
  let : Finite (ConnectedComponents ↥U) := D.finite_material_faces hr
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hOpen := F.isOpen_prefixFace f hU depth
  let C := connectedComponentIn U (F.representative f).val
  by_cases hp : x ∈ F.prefixFace f depth
  · exact ⟨Unit,inferInstance,⟨MaterialCenteredBankFamily.ofInterior hOpen hp⟩⟩
  have hxc : x ∈ closure C := closure_mono (sdiff_subset : F.prefixFace f depth ⊆ C) hx
  by_cases hC : x ∈ C
  · have hSlit : x ∈ F.prefixClosedSlits f depth := by by_contra h; exact hp ⟨hC,h⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hSlit
    obtain ⟨m,_,hB⟩ := F.exists_centered_prefix_banks_of_mem_internal_slit hU f depth hC k.val k.property hk
    exact ⟨Fin m,inferInstance,hB⟩
  · have hOpenC : IsOpen C := hU.connectedComponentIn
    have hFront : x ∈ frontier (connectedComponentIn U (F.representative f).val) := by
      change x ∈ frontier C
      rw [hOpenC.frontier_eq]
      exact ⟨hxc,hC⟩
    exact @RegularBallCoordinateArrangement.exists_centered_prefixFace_banks_of_original_frontier
      M E _ _ _ _ _ _ _ S y r D F j hCharts hMin hr hC2 f depth x hFront

include j hCharts hMin in
set_option maxHeartbeats 1000000 in
/-- Every prefix of the prescribed chain produces a compact Hausdorff
cut-open space. Over the physical closure its germs are independently
defined from that prefix's actual open material domain. -/
public theorem compactSpace_prefixCutOpen (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (f : ConnectedComponents ↥U) (depth : ℕ) : CompactSpace (MaterialCutOpen (F.prefixFace f depth)) := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hCl : closure (F.prefixFace f depth) = closure (F.finalFace f) :=
    (F.closure_prefixFace f depth hC).trans (F.closure_finalFace f hC).symm
  have hK : IsCompact (closure (F.prefixFace f depth)) := hCl.symm ▸ D.isCompact_closure_finalFace F f
  apply MaterialCutOpen.compactSpace hK
  intro x
  exact D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f depth x.property

include j hCharts hMin in
set_option maxHeartbeats 1000000 in
/-- The genuine cut-open spaces at two depths of the same original chain
have a continuous, surjective comparison over the identity of physical
material points. It reaches every coarser boundary point from the finer
boundary, and is one-to-one over every locally unchanged material point. -/
public theorem exists_compareCutOpen_prefixes (hr : 0 ≤ r)
    (hC2 : ∀ i k, ContDiffOn ℝ 2 (D.score i ∘ S.inverse k) (S.charts k).target)
    (f : ConnectedComponents ↥U) {a b : ℕ} (hab : a ≤ b) :
    let A := F.prefixFace f a
    let B := F.prefixFace f b
    ∃ q : MaterialCutOpen B → MaterialCutOpen A, Continuous q ∧ Surjective q ∧
      (∀ p, (q p).project.val = p.project.val) ∧
      (∀ z : ↥(MaterialCutOpen.boundary A), ∃ p : ↥(MaterialCutOpen.boundary B), q p.val = z.val) ∧
      ∀ p p' : MaterialCutOpen B, A =ᶠ[𝓝 p.project.val] B → (q p = q p' ↔ p = p') := by
  intro A B
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace Plane M
  have hU : IsOpen U := (Metric.isOpen_ball.preimage S.proper.continuous).sdiff D.isClosed_graph
  have hC : IsOpen (connectedComponentIn U (F.representative f).val) := hU.connectedComponentIn
  have hA : IsOpen A := F.isOpen_prefixFace f hU a
  have hB : IsOpen B := F.isOpen_prefixFace f hU b
  have hSub : B ⊆ A := F.prefixFace_mono f hab
  have hClosure : closure A = closure B :=
    (F.closure_prefixFace f a hC).trans (F.closure_prefixFace f b hC).symm
  have hLocal (x : ↥(closure B)) : ∃ ι : Type, Nonempty (MaterialCenteredBankFamily A x.val ι) := by
    have hxA : x.val ∈ closure A := hClosure.symm ▸ x.property
    obtain ⟨ι,_,h⟩ := D.exists_centered_prefixFace_banks F j hCharts hMin hr hC2 f a
      (x := x.val) hxA
    exact ⟨ι,h⟩
  let : CompactSpace (MaterialCutOpen B) := D.compactSpace_prefixCutOpen F j hCharts hMin hr hC2 f b
  have hDense : A ⊆ closure B := (subset_closure : A ⊆ closure A).trans hClosure.le
  exact ⟨MaterialCutOpen.forgetCuts hSub hLocal,MaterialCutOpen.continuous_forgetCuts hSub hLocal,
    MaterialCutOpen.surjective_forgetCuts hA hB hSub hDense hLocal,
    MaterialCutOpen.forgetCuts_project_val hSub hLocal,
    MaterialCutOpen.surjective_forgetCuts_boundary hA hB hSub hDense hLocal,
    MaterialCutOpen.forgetCuts_eq_iff_of_eventuallyEq hSub hLocal⟩

end RegularBallCoordinateArrangement

end LeanGeometry.Ilmanen1995
