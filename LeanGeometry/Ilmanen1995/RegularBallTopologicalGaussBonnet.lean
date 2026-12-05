module

public import LeanGeometry.Ilmanen1995.RegularBallConformingGaussBonnet
public import LeanGeometry.Ilmanen1995.RegularBallFlagEuler
import LeanGeometry.Ilmanen1995.MaterialGaussianCurvature

/-! # Gauss–Bonnet with the singular Euler characteristic of the real cut -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open Function MeasureTheory Set Topology
open scoped ContDiff unitInterval

universe u

local notation "Plane" => ℝ × ℝ
local notation "J°" => Ioo (0 : ℝ) 1

variable {M A : Type u} {E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}
  {D : RegularBallCoordinateArrangement S y r}
  {F : MaterialFaceSlitFamily (S.position ⁻¹' Metric.ball y r \ D.graph)}
  {k : ℕ} {path : A → I → M} {d : RegularBallSharedChordData F k path}
  (C : IndexedRegularBallCut d)
  {EI EB : Type u} (mesh : C.ClosedSideIncidence EI EB)

/-- The Gaussian curvature integral on the open material cut plus its
actual induced boundary integral equals the singular Euler characteristic
of the closed material cut, with Ilmanen's inward conormal sign. -/
public theorem IndexedRegularBallCut.integral_gaussianCurvature_add_arclength_eq_euler
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (tail : EB ≃ C.BoundaryVertex)
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let a := mesh.sides.symm (.inr e)
      kg (C.materialEdge a t) = geodesicCurvature (S.position ∘ C.materialEdge a)
        (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)) t) :
    let arc := C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e))
    Integrable kg arc ∧
      (∫ x in S.position ⁻¹' Metric.ball y r, S.gaussianCurvature x ∂S.area) +
        (∫ x, kg x ∂arc) =
        2 * Real.pi * (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) := by
  intro arc
  let : Finite EI := mesh.finiteInteriorSide C
  let : Finite EB := mesh.finiteBoundarySide C
  have hEuler := congrArg (fun a : ℤ ↦ (a : ℝ)) (C.materialEulerCharacteristic_of_closedSides hr mesh)
  push_cast at hEuler
  rw [hEuler]
  exact C.integral_gaussianCurvature_add_sphereArclength mesh hr hSmooth tail kg hkg hRead

/-- The curvature-energy identity from equation (9), before expanding
the Euler characteristic using the components and the capped genus.
The immersion and all integrals use the actual material cut. -/
public theorem IndexedRegularBallCut.integral_secondFundamentalSq_eq_mean_and_boundary
    (hr : 0 ≤ r)
    (hSmooth : ∀ j, ContDiffOn ℝ 3 (S.position ∘ S.inverse j) (S.charts j).target)
    (tail : EB ≃ C.BoundaryVertex)
    (kg : M → ℝ) (hkg : Measurable kg)
    (hRead : ∀ e t, t ∈ J° →
      let a := mesh.sides.symm (.inr e)
      kg (C.materialEdge a t) = geodesicCurvature (S.position ∘ C.materialEdge a)
        (planarImmersionPathConormal (S.position ∘ C.materialFace a.1) (coordinateTriangleEdge a.2)) t) :
    let arc := C.nativeBoundaryArclength (fun e ↦ mesh.sides.symm (.inr e))
    Integrable kg arc ∧
    (∫ x in S.position ⁻¹' Metric.ball y r, S.secondFundamentalSq x ∂S.area) =
      (∫ x in S.position ⁻¹' Metric.ball y r, ‖S.meanCurvature x‖ ^ 2 ∂S.area) -
        4 * Real.pi * (materialEulerCharacteristic ↥(S.position ⁻¹' Metric.closedBall y r) : ℝ) +
        2 * ∫ x, kg x ∂arc := by
  intro arc
  obtain ⟨hIntegrable,hGauss⟩ := C.integral_gaussianCurvature_add_arclength_eq_euler mesh hr hSmooth tail kg hkg hRead
  let K := S.position ⁻¹' Metric.closedBall y r
  let U := S.position ⁻¹' Metric.ball y r
  have hK : IsCompact K := S.proper.isCompact_preimage (isCompact_closedBall _ _)
  have hUK : U ⊆ K := preimage_mono Metric.ball_subset_closedBall
  let : IsFiniteMeasureOnCompacts S.area := S.area_compact_finite
  have integrableOpen (g : M → ℝ) (hg : Continuous g) : IntegrableOn g U S.area :=
    (hg.continuousOn.integrableOn_compact' hK hK.isClosed.measurableSet).mono_set hUK
  have h₂ := integrableOpen S.secondFundamentalSq S.continuous_secondFundamentalSq
  have h₁ := integrableOpen (fun x ↦ ‖S.meanCurvature x‖ ^ 2) (S.continuous_meanCurvature.norm.pow 2)
  have hGauss' :
      ((∫ x in U, ‖S.meanCurvature x‖ ^ 2 ∂S.area) - (∫ x in U, S.secondFundamentalSq x ∂S.area)) / 2 +
        ∫ x, kg x ∂arc = 2 * Real.pi * (materialEulerCharacteristic ↥K : ℝ) := by
    unfold ProperImmersedSurfaceSlice.gaussianCurvature at hGauss
    rw [integral_div,integral_sub h₁ h₂] at hGauss
    exact hGauss
  refine ⟨hIntegrable,?_⟩
  change (∫ x in U, S.secondFundamentalSq x ∂S.area) = _
  linarith

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
