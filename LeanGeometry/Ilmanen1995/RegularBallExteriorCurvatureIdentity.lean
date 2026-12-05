module

public import LeanGeometry.Ilmanen1995.RegularBallCappedCurvatureIdentity
public import LeanGeometry.Ilmanen1995.RadialKernelExteriorCutArclength
import LeanGeometry.Ilmanen1995.CutComponents

/-! # Equation (9) with the common exterior coarea measure -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold unitInterval

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J°" => Ioo (0 : ℝ) 1
local notation "std" => Module.Basis.finTwoProd ℝ

variable {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace Plane M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ}

set_option maxHeartbeats 1300000 in
/-- The curvature identity on the actual compact regular cut, using
the same exterior coarea measure at this radius. The returned mesh
retains the true spherical arcs and the inward radial sign. The
inner component count and ambient capped genus bound use the actual
material sets of the cut. -/
public theorem exists_regularBall_component_curvatureIdentity_exterior
    (K : S.RadialCoareaKernel y 1)
    {n : ℕ∞ω} (hn : n ≠ 0) [IsManifold IP n M]
    {R : ℝ} (hInner : 1 < r) (hrR : r < R)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖ ^ 2 = r ^ 2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖ ^ 2) (S.charts j x) ≠ 0)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2))
    (hLevel : ∀ x, ‖S.position x-y‖ ^ 2 = r ^ 2 →
      mvfderiv IP (fun w ↦ ‖S.position w-y‖ ^ 2) x ≠ 0)
    {G : ℕ} (hG : materialTwiceCappedGenus n (S.position ⁻¹' Metric.ball y R) ≤ (G : ℕ∞)) :
    ∃ (P : CompactSmoothSubsurface M n) (D : RegularBallCoordinateArrangement S y r)
      (F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph))
      (A : Type u) (k : ℕ) (path : A → I → M)
      (d : RegularBallSharedChordData F k path) (C : IndexedRegularBallCut d)
      (EI EB : Type u) (mesh : C.ClosedSideIncidence EI EB) (kg : M → ℝ),
      let side := fun e : EB ↦ mesh.sides.symm (.inr e)
      let arc := K.exteriorSlice r
      let c := Nat.card (ConnectedComponents P.carrier)
      let b := Nat.card (ConnectedComponents P.boundary)
      let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
      let inner := ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)
      P.carrier = S.position ⁻¹' Metric.closedBall y r ∧
      (∀ p : P.carrier, p ∈ P.boundary ↔ p.val ∈ S.position ⁻¹' Metric.sphere y r) ∧
      inner.Finite ∧ inner.ncard ≤ c ∧ g ≤ (G : ℚ) / 2 ∧
      Measurable kg ∧ Integrable kg arc ∧
      ((⋃ e, C.materialEdge (side e) '' J°) =
        (S.position ⁻¹' Metric.sphere y r) \ range C.cornerPoint) ∧
      (∀ (e : EB) (t : ℝ), t ∈ J° →
        let a := side e
        let j := C.idx a.1.1
        let X := S.position ∘ S.inverse j
        let z := C.coordinates a.1 (coordinateTriangleEdge a.2 t)
        let g := Huisken1990.chartGradient X std (fun w ↦ ‖X w-y‖) z
        kg (C.materialEdge a t) = ⟪curveCurvatureVector (S.position ∘ C.materialEdge a) t,-‖g‖⁻¹ • g⟫_ℝ) ∧
      (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) =
        (∫ x in P.carrier, ‖S.meanCurvature x‖ ^ 2 ∂S.area) -
          8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b +
          2 * ∫ x, kg x ∂arc := by
  have hr : 0 < r := zero_lt_one.trans hInner
  obtain ⟨P,hP,hB⟩ := S.exists_closedBallSmoothSubsurface y hn hr.le hρ hLevel
  have hInnerCut : S.position ⁻¹' Metric.ball y 1 ⊆ P.carrier := by
    rw [hP]
    exact preimage_mono ((Metric.ball_subset_ball hInner.le).trans Metric.ball_subset_closedBall)
  let := P.atlas
  let : LocallyConnectedSpace P.carrier := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hCount := finite_components_meeting_and_ncard_le hInnerCut P.isCompact_carrier
  have hGenus := P.cappedGenusDefect_le_of_materialTwiceCappedGenus_le
    (hP.symm ▸ preimage_mono (Metric.closedBall_subset_ball hrR)) hG
  obtain ⟨D,F,A,k,path,d,C,EI,EB,mesh,kg,hkg,hInt,hCover,hRead,hEq⟩ :=
    S.exists_regularBall_curvatureIdentity y hr hReg hSmooth
  have hArc := C.nativeBoundaryArclength_eq_exteriorSlice_of_open_cover K hInner hFull mesh hCover
  rw [hArc] at hInt hEq
  refine ⟨P,D,F,A,k,path,d,C,EI,EB,mesh,kg,hP,hB,hCount.1,hCount.2,hGenus,
    hkg,hInt,hCover,hRead,?_⟩
  have hCut : S.position ⁻¹' Metric.ball y r =ᵐ[S.area] P.carrier :=
    hP.symm ▸ C.openBall_ae_eq_closedBall
  simp only [setIntegral_congr_set hCut] at hEq
  have hEuler := S.closedBall_euler_eq_cappedGenusDefect y P hP
  dsimp only at hEuler
  linarith

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
