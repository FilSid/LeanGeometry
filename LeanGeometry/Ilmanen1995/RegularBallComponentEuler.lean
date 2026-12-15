module

public import LeanGeometry.Ilmanen1995.CompactOpenCurvatureEnergy
public import LeanGeometry.Ilmanen1995.RegularBallCappedCurvatureIdentity
public import LeanGeometry.Ilmanen1995.MaterialArrangementComponents
public import LeanGeometry.Ilmanen1995.RegularBallFreeSides
import all LeanGeometry.Ilmanen1995.CompactOpenCurvatureEnergy
import all LeanGeometry.Ilmanen1995.RegularBallFreeSides
import all LeanGeometry.Ilmanen1995.CurvedTriangleGaussBonnet
import all LeanGeometry.Ilmanen1995.RegularBallMaterialDirections

/-! # Euler characteristic and low-energy regular cuts -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff ENNReal Manifold
open TopologicalSpace (Opens)

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace Plane M] [T2Space M] [SecondCountableTopology M]
  [IsManifold planeModel ∞ M] (S : ProperImmersedSurfaceSlice M E)
  [Nonempty M] (y : E) {r : ℝ}
local notation "cut" => S.position ⁻¹' Metric.closedBall y r

/-- With less than `π/2` of the squared second fundamental form on the
open ball, every regular closed cut has finite component count bounding
its Euler characteristic from above. Components are counted on the
material surface, with all coincident sheets retained. -/
public theorem euler_le_components_of_regular_ball_of_small_energy (hr : 0 ≤ r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (he : (∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area) < Real.pi/2) :
    Finite (ConnectedComponents ↥(cut)) ∧
      materialEulerCharacteristic ↥(cut) ≤ (Nat.card (ConnectedComponents ↥(cut)) : ℤ) := by
  have h := exists_regularBall_conformingNativeSideMesh S y hr hReg
  unfold HasConformingRegularBallNativeSideMesh at h
  obtain ⟨D,F,γ,n,p,m,q,k,d,C,_,_,mesh,_⟩ := h
  let : Finite _ := mesh.finiteInteriorSide C
  let : Finite _ := mesh.finiteBoundarySide C
  have hK : IsCompact (cut) := S.proper.isCompact_preimage (isCompact_closedBall y r)
  have hc : Finite (ConnectedComponents ↥(cut)) := by
    apply finite_connectedComponents_of_compact_local_finite_cover (ι := C.Triangle) hK Subset.rfl
    intro x _
    refine ⟨univ,fun i ↦ C.materialFace i '' standardCoordinateTriangle,isOpen_univ,mem_univ _,?_,?_⟩
    · intro i
      refine ⟨convex_standardCoordinateTriangle.isPreconnected.image _
        (fun _ hz ↦ (materialFace_continuousAt C i hz).continuousWithinAt),?_⟩
      rw [← C.iUnion_materialFace]
      exact subset_iUnion (fun i ↦ C.materialFace i '' standardCoordinateTriangle) _
    rw [C.iUnion_materialFace]
    exact inter_subset_left
  rw [setIntegral_congr_set C.openBall_ae_eq_closedBall] at he
  exact ⟨hc,euler_bound_excluding_clopen C mesh hr (S.no_compact_open_of_small_energy hK he)⟩

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
