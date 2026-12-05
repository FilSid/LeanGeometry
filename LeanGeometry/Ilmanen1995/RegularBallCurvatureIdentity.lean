module

public import LeanGeometry.Ilmanen1995.RegularBallNativeSideMesh
public import LeanGeometry.Ilmanen1995.RegularBallTopologicalGaussBonnet
public import LeanGeometry.Ilmanen1995.RegularBallSphereOpenBoundaryPartition
import LeanGeometry.Ilmanen1995.RegularBallSphereEdgeInward

/-! # Curvature identity on the actual regular material sphere cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace unitInterval

universe u

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ

set_option maxHeartbeats 1300000 in
/-- On a positive regular ball cut, produce actual induced arclength and
signed geodesic curvature and verify the curvature-energy identity in
Euler form. The boundary sign is the inward normalized radial gradient,
and the Euler characteristic is singular homology of the closed section. -/
public theorem exists_regularBall_curvatureIdentity
    {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ} (hr : 0 < r)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x - y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z) - y‖ ^ 2) (S.charts j x) ≠ 0)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target) :
    ∃ D : RegularBallCoordinateArrangement S y r,
      ∃ (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
        (A : Type u) (k : ℕ) (path : A → I → M)
        (d : RegularBallSharedChordData F k path) (C : IndexedRegularBallCut d)
        (EI EB : Type u) (mesh : C.ClosedSideIncidence EI EB) (kg : M → ℝ),
        let side := fun e : EB ↦ mesh.sides.symm (.inr e)
        let arc := C.nativeBoundaryArclength side
        Measurable kg ∧ Integrable kg arc ∧
        ((⋃ e, C.materialEdge (side e) '' J°) =
          (S.position ⁻¹' Metric.sphere y r) \ range C.cornerPoint) ∧
        (∀ (e : EB) (t : ℝ), t ∈ J° →
          let c := side e
          let j := C.idx c.1.1
          let X := S.position ∘ S.inverse j
          let z := C.coordinates c.1 (coordinateTriangleEdge c.2 t)
          let g := Huisken1990.chartGradient X std (fun w ↦ ‖X w-y‖) z
          kg (C.materialEdge c t) = ⟪curveCurvatureVector (S.position ∘ C.materialEdge c) t,-‖g‖⁻¹ • g⟫_ℝ) ∧
        (∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area) =
          (∫ x in S.position ⁻¹' Metric.ball y r, ‖S.meanCurvature x‖ ^ 2 ∂S.area) -
            4 * Real.pi * (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) +
            2 * ∫ x, kg x ∂arc := by
  have h := exists_regularBall_conformingNativeSideMesh S y hr.le hReg
  unfold HasConformingRegularBallNativeSideMesh at h
  obtain ⟨D,F,γ,n,p,m,q,k,d,C,_,hSphere,mesh,_,hRead,hRanks,next,tail,_,_⟩ := h
  let side := fun e ↦ mesh.sides.symm (.inr e)
  obtain ⟨hLevel,hDisjoint,_,hCover⟩ :=
    C.sphereOpenBoundary_materialEdge_partition_of_readout mesh _ hRead hSphere hRanks
  let _ := @Fintype.ofFinite _ (mesh.finiteBoundarySide C)
  obtain ⟨kg,hkg,_,hReadKG,_⟩ := C.exists_nativeBoundaryCurvatureIntegral side hDisjoint
  obtain ⟨hIntegrable,hEq⟩ :=
    C.integral_secondFundamentalSq_eq_mean_and_boundary mesh hr.le hSmooth tail kg hkg hReadKG
  refine ⟨D,F,_,k,_,d,C,_,_,mesh,kg,hkg,hIntegrable,hCover,?_,hEq⟩
  intro e t ht
  dsimp only
  have hG := C.sphereEdge_conormal_eq_inward_radial hr (side e) (hLevel e) ht
  change kg (C.materialEdge (side e) t) = _
  rw [hReadKG e t ht]
  unfold geodesicCurvature
  rw [hG]

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
