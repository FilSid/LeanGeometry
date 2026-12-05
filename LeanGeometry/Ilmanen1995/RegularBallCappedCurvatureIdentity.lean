module

public import LeanGeometry.Ilmanen1995.RegularBallCurvatureIdentity
public import LeanGeometry.Ilmanen1995.RegularComplementaryCut
import LeanGeometry.Ilmanen1995.TriangulatedMaterialArea
import LeanGeometry.Ilmanen1995.RegularBallAtlasGaussBonnet
import LeanGeometry.Ilmanen1995.CutComponents
import all LeanGeometry.Ilmanen1995.RegularComplementaryCut

/-! # The component and capped-genus form of the actual cut identity -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set Topology
open scoped ContDiff Manifold unitInterval

universe u

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "J°" => Ioo (0 : ℝ) 1
local notation "Δ" => standardCoordinateTriangle

variable {M : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (S : ProperImmersedSurfaceSlice M E) (y : E) {r : ℝ}

omit [T2Space M] [BorelSpace M] in
/-- The proper regular material ball, with the smooth structure coming
from the ambient material surface, carries its actual compact boundary. -/
public theorem exists_closedBallSmoothSubsurface {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M] (hr : 0 ≤ r)
    (hρ : ContMDiff IP IR n (fun x ↦ ‖S.position x-y‖ ^ 2))
    (hReg : ∀ x, ‖S.position x-y‖ ^ 2 = r ^ 2 →
      mvfderiv IP (fun w ↦ ‖S.position w-y‖ ^ 2) x ≠ 0) :
    ∃ P : CompactSmoothSubsurface M n,
      P.carrier = S.position ⁻¹' Metric.closedBall y r ∧
      ∀ p : P.carrier, p ∈ P.boundary ↔ p.val ∈ S.position ⁻¹' Metric.sphere y r := by
  have hSet : {x | ‖S.position x-y‖ ^ 2 ≤ r ^ 2} = S.position ⁻¹' Metric.closedBall y r := by
    ext x
    change ‖S.position x-y‖ ^ 2 ≤ r ^ 2 ↔ dist (S.position x) y ≤ r
    rw [dist_eq_norm,sq_le_sq₀ (norm_nonneg _) hr]
  have hK : IsCompact {x | ‖S.position x-y‖ ^ 2 ≤ r ^ 2} :=
    hSet.symm ▸ S.proper.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨P,hP,hB⟩ := exists_compactSmoothSubsurface_of_isCompact_regular_sublevel hn hρ hK hReg
  refine ⟨P,hP.trans hSet,fun p ↦ (hB p).trans ?_⟩
  change ‖S.position p.val-y‖ ^ 2 = r ^ 2 ↔ dist (S.position p.val) y = r
  rw [dist_eq_norm,sq_eq_sq₀ (norm_nonneg _) hr]

omit [T2Space M] [BorelSpace M] [FiniteDimensional ℝ E] in
/-- The compact regular cut's Euler term in (9), with exact component,
boundary and half-integral capped defect normalization. -/
public theorem closedBall_euler_eq_cappedGenusDefect {n : ℕ∞ω}
    (P : CompactSmoothSubsurface M n)
    (hP : P.carrier = S.position ⁻¹' Metric.closedBall y r) :
    let c := Nat.card (ConnectedComponents P.carrier)
    let b := Nat.card (ConnectedComponents P.boundary)
    let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
    (-4 * Real.pi) * (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) =
      (-8 * Real.pi) * c + (8 * Real.pi) * (g : ℝ) + (4 * Real.pi) * b := by
  intro c b g
  rw [← materialEulerCharacteristic_congr (Homeomorph.setCongr hP)]
  dsimp only [g,cappedGenusDefect]
  push_cast
  ring

variable {S y}
variable {A : Type u} {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)

include C in
omit [FiniteDimensional ℝ E] in
/-- The closed sphere contributes zero induced area. Thus taking the
open or closed cut does not change an area integral. -/
public theorem IndexedRegularBallCut.openBall_ae_eq_closedBall :
    S.position ⁻¹' Metric.ball y r =ᵐ[S.area] S.position ⁻¹' Metric.closedBall y r := by
  classical
  let _ := Fintype.ofFinite C.Triangle
  rw [← C.iUnion_materialFace]
  exact material_open_cut_ae_eq_of_triangle_cover S.area
    (fun i : C.Triangle ↦ S.charts (C.idx i.1)) (fun i ↦ S.inverse (C.idx i.1))
    (fun i ↦ S.inverseMeasurable (C.idx i.1)) (fun i ↦ S.inverse_eq (C.idx i.1))
    (fun i ↦ S.position ∘ S.inverse (C.idx i.1)) (fun i ↦ S.area_chart (C.idx i.1))
    C.coordinates (fun i ↦ (((C.pieces i.1).smooth i.2).differentiable (by decide)).differentiableOn)
    (fun i ↦ C.in_target i.1 i.2)
    (C.iUnion_materialFace.symm ▸ preimage_mono Metric.ball_subset_closedBall)
    C.closedCut_sdiff_openBall_subset_triangle_frontiers

/-- Equation (9) in its component-and-capped-defect form on the actual
closed material cut, with the induced arclength integral of its own
signed boundary curvature. -/
public theorem IndexedRegularBallCut.integral_secondFundamentalSq_eq_cappedDefect
    {EI EB : Type u} (mesh : C.ClosedSideIncidence EI EB)
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (tail : EB ≃ C.BoundaryVertex)
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let a := mesh.sides.symm (.inr e)
      kg (C.materialEdge a t) = geodesicCurvature (S.position ∘ C.materialEdge a)
        (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)) t)
    {n : ℕ∞ω} (P : CompactSmoothSubsurface M n)
    (hP : P.carrier = S.position ⁻¹' Metric.closedBall y r) :
    let arc := C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e))
    let c := Nat.card (ConnectedComponents P.carrier)
    let b := Nat.card (ConnectedComponents P.boundary)
    let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
    (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) =
      (∫ x in P.carrier, ‖S.meanCurvature x‖ ^ 2 ∂S.area) -
        8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b +
        2 * ∫ x, kg x ∂arc := by
  intro arc c b g
  have h := (C.integral_secondFundamentalSq_eq_mean_and_boundary mesh hr hSmooth tail kg hkg hRead).2
  have hCut : S.position ⁻¹' Metric.ball y r =ᵐ[S.area] P.carrier :=
    hP.symm ▸ C.openBall_ae_eq_closedBall
  simp only [setIntegral_congr_set hCut] at h
  have hEuler := S.closedBall_euler_eq_cappedGenusDefect y P hP
  change (-4 * Real.pi) * (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) =
    (-8 * Real.pi) * c + (8 * Real.pi) * (g : ℝ) + (4 * Real.pi) * b at hEuler
  linarith

set_option maxHeartbeats 750000 in
/-- The component form of (9) on a proper regular material cut. It uses
the actual boundary measure and produces the two topological comparisons
needed by the radial estimate. The enclosing region is the ambient material
ball of radius R and G bounds twice its capped Euler genus. -/
public theorem exists_regularBall_component_curvatureIdentity
    [SecondCountableTopology M] [Nonempty M] {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold IP n M] {R : ℝ} (hInner : 1 ≤ r) (hrR : r < R)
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
      let arc := C.nativeBoundaryArclength (fun e : EB ↦ mesh.sides.symm (.inr e))
      let c := Nat.card (ConnectedComponents P.carrier)
      let b := Nat.card (ConnectedComponents P.boundary)
      let g := cappedGenusDefect c b (materialEulerCharacteristic P.carrier)
      let inner := ConnectedComponents.mk '' (S.position ⁻¹' Metric.ball y 1)
      P.carrier = S.position ⁻¹' Metric.closedBall y r ∧
      (∀ p : P.carrier, p ∈ P.boundary ↔ p.val ∈ S.position ⁻¹' Metric.sphere y r) ∧
      inner.Finite ∧ inner.ncard ≤ c ∧ g ≤ (G : ℚ) / 2 ∧
      Measurable kg ∧ Integrable kg arc ∧
      (∫ x in P.carrier, S.secondFundamentalSq x ∂S.area) =
        (∫ x in P.carrier, ‖S.meanCurvature x‖ ^ 2 ∂S.area) -
          8 * Real.pi * c + 8 * Real.pi * (g : ℝ) + 4 * Real.pi * b +
          2 * ∫ x, kg x ∂arc := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hInner
  obtain ⟨P,hP,hB⟩ := S.exists_closedBallSmoothSubsurface y hn hr.le hρ hLevel
  have hInnerCut : S.position ⁻¹' Metric.ball y 1 ⊆ P.carrier := by
    rw [hP]
    exact preimage_mono ((Metric.ball_subset_ball hInner).trans Metric.ball_subset_closedBall)
  let := P.atlas
  let : LocallyConnectedSpace P.carrier := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have hCount := finite_components_meeting_and_ncard_le hInnerCut P.isCompact_carrier
  have hGenus := P.cappedGenusDefect_le_of_materialTwiceCappedGenus_le
    (hP.symm ▸ preimage_mono (Metric.closedBall_subset_ball hrR)) hG
  obtain ⟨D,F,A,k,path,d,C,EI,EB,mesh,kg,hkg,hInt,_,_,hEq⟩ :=
    S.exists_regularBall_curvatureIdentity y hr hReg hSmooth
  refine ⟨P,D,F,A,k,path,d,C,EI,EB,mesh,kg,hP,hB,hCount.1,hCount.2,hGenus,hkg,hInt,?_⟩
  have hCut : S.position ⁻¹' Metric.ball y r =ᵐ[S.area] P.carrier :=
    hP.symm ▸ C.openBall_ae_eq_closedBall
  simp only [setIntegral_congr_set hCut] at hEq
  have hEuler := S.closedBall_euler_eq_cappedGenusDefect y P hP
  dsimp only at hEuler
  linarith

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
