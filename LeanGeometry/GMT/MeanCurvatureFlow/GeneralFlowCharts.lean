module

public import LeanGeometry.GMT.MeanCurvatureFlow.GeneralFlow

/-! # Time-dependent material charts of a smooth flow -/

namespace LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

noncomputable section
local notation "V(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "I(" n ")" => 𝓘(ℝ, V(n))
local notation "X(" n ")" => (Fin n → ℝ)
variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace V(n) P]
  [IsManifold I(n) ∞ P] [MeasurableSpace P] {U : Set ℝ}
  (A : GeneralSmoothFlow n P U) (B : Huisken1990.SmoothMaterialCover n P)

/-- The charted spacetime position is smooth on the entire open time domain. -/
public theorem chart_position_contDiffOn (hU : IsOpen U) (i : Fin B.count) :
    ContDiffOn ℝ 2 (fun z : ℝ × X(n) ↦ A.position (z.1, B.coords.chart i z.2))
      (U ×ˢ univ) := by
  intro z hz
  exact ((A.smooth_material_position B hU hz.1 i z.2).of_le (by simp)).contDiffWithinAt

/-- The spatial differential of a spacetime chart is the differential of its
fixed-time slice. -/
public theorem material_spatial_fderiv (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (i : Fin B.count) (x v : X(n)) :
    fderiv ℝ (fun y ↦ A.position (t,B.coords.chart i y)) x v =
      fderiv ℝ (fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) (t,x) (0,v) := by
  change fderiv ℝ ((fun z : ℝ × X(n) ↦ A.position (z.1,B.coords.chart i z.2)) ∘ Prod.mk t) x v = _
  rw [((A.smooth_material_position B hU ht i x).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x) |>.fderiv]
  rfl

/-- Every spatial tangent frame in a time-dependent material chart is regular. -/
public theorem material_frame_linearIndependent (hU : IsOpen U) (i : Fin B.count)
    (z : ℝ × X(n)) (hz : z ∈ U ×ˢ univ) :
    LinearIndependent ℝ (fun j : Fin n ↦
      fderiv ℝ (fun w : ℝ × X(n) ↦ A.position (w.1,B.coords.chart i w.2)) z
        (0, Pi.single j 1)) := by
  have h := A.chart_tangent_linearIndependent B hU hz.1 i z.2
  convert h using 1
  funext j
  exact (A.material_spatial_fderiv B hU hz.1 i z.2 (Pi.single j 1)).symm

end
end LeanGeometry.GMT.MeanCurvatureFlow.GeneralSmoothFlow
