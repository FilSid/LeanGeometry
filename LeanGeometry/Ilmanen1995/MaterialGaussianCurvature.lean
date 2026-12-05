module

public import LeanGeometry.Ilmanen1995.MaterialSliceCurvature
public import LeanGeometry.Ilmanen1995.PlanarImmersedGaussBonnet

/-! # Gaussian curvature of an immersed material slice -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set
open scoped Topology

local notation "Plane" => ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ambient contractions defining the planar Gaussian curvature use
only the germ of the position map at the material point. -/
public theorem planarImmersionGaussCurvature_eq_of_eventuallyEq
    {F G : Plane → E} {z : Plane} (h : F =ᶠ[𝓝 z] G) :
    planarImmersionGaussCurvature F z = planarImmersionGaussCurvature G z := by
  unfold planarImmersionGaussCurvature
  rw [chartMeanCurvatureVector_congr_of_eventuallyEq h,
    chartSecondFundamentalSq_congr_of_eventuallyEq h]

namespace ProperImmersedSurfaceSlice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

/-- The intrinsic Gaussian curvature as a field on the actual material
surface. The two contractions use the immersed second fundamental form. -/
@[expose] public noncomputable def gaussianCurvature (S : ProperImmersedSurfaceSlice M E)
    (x : M) : ℝ := (‖S.meanCurvature x‖ ^ 2 - S.secondFundamentalSq x) / 2

public theorem continuous_gaussianCurvature (S : ProperImmersedSurfaceSlice M E) :
    Continuous S.gaussianCurvature :=
  ((S.continuous_meanCurvature.norm.pow 2).sub S.continuous_secondFundamentalSq).div_const _

/-- The material Gaussian curvature agrees with the planar formula in
every chart on its open target, including on overlapping sheets. -/
public theorem gaussianCurvature_eq_chart (S : ProperImmersedSurfaceSlice M E)
    {i : ℕ} {z : Plane} (hz : z ∈ (S.charts i).target) :
    S.gaussianCurvature (S.inverse i z) =
      planarImmersionGaussCurvature (S.position ∘ S.inverse i) z := by
  have hx : S.inverse i z ∈ (S.charts i).source :=
    (S.inverse_eq i hz).symm ▸ (S.charts i).map_target hz
  have hp : S.charts i (S.inverse i z) = z := by
    rw [S.inverse_eq i hz, (S.charts i).right_inv hz]
  have hH := materialMeanCurvature_eq_chart S.charts S.inverse S.cover S.position
    S.inverse_eq S.transitions S.smooth S.frameIndependent hx
  rw [hp] at hH
  have hA := S.secondFundamentalSq_eq_chart hx
  rw [hp] at hA
  unfold gaussianCurvature planarImmersionGaussCurvature
  rw [show S.meanCurvature (S.inverse i z) = _ from hH, hA]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
