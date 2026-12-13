module

public import LeanGeometry.Ilmanen1995.NormalizedLowDefectSlices
import LeanGeometry.Ilmanen1995.NormalizedOscillationLimit

/-! # All-center quadratic area growth of an actual zoomed slice -/

namespace LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]
  [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The all-center quadratic area bound persists under an actual
parabolic material zoom. The estimate also covers nonpositive radii,
for which the open ball is empty. -/
public theorem surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale)
    {D : ℝ} (hArea : ∀ x : E, ∀ r > 0,
      (S.area.map S.position) (Metric.ball x r) ≤ ENNReal.ofReal (D * r ^ 2))
    (x : E) (r : ℝ) :
    surfaceVarifoldMass (S.parabolicZoom y hScale).varifold (Metric.ball x r) ≤
      ENNReal.ofReal (D * r ^ 2) := by
  by_cases hr : 0 < r
  · rw [(S.parabolicZoom y hScale).surfaceVarifoldMass_eq, S.area_map_parabolicZoom y hScale]
    exact parabolicAreaRescale_ball_le_of_quadratic_bound y x hScale hArea hr
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hr), measure_empty]
    exact zero_le

/-- In material coordinates the same zoomed area bound holds for the
real measure of the full preimage of any ambient open ball. -/
public theorem area_real_preimage_ball_parabolicZoom_le_of_quadratic_bound
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale)
    {D : ℝ} (hD : 0 ≤ D) (hArea : ∀ x : E, ∀ r > 0,
      (S.area.map S.position) (Metric.ball x r) ≤ ENNReal.ofReal (D * r ^ 2))
    (x : E) (r : ℝ) :
    (S.parabolicZoom y hScale).area.real
      ((S.parabolicZoom y hScale).position ⁻¹' Metric.ball x r) ≤ D * r ^ 2 := by
  let S' := S.parabolicZoom y hScale
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (S.surfaceVarifoldMass_parabolicZoom_ball_le_of_quadratic_bound y hScale hArea x r)
  change (surfaceVarifoldMass S'.varifold (Metric.ball x r)).toReal ≤ _ at h
  rw [S'.surfaceVarifoldMass_eq, Measure.map_apply S'.proper.continuous.measurable
    measurableSet_ball, ENNReal.toReal_ofReal (mul_nonneg hD (sq_nonneg _))] at h
  exact h

/-- The centered material open-ball bound in the coordinates of the
zoom is the same estimate specialized to the origin. -/
public theorem area_real_preimageBall_parabolicZoom_le_of_quadratic_bound
    (S : ProperImmersedSurfaceSlice M E) (y : E) {scale : ℝ} (hScale : 0 < scale)
    {D : ℝ} (hD : 0 ≤ D) (hArea : ∀ x : E, ∀ r > 0,
      (S.area.map S.position) (Metric.ball x r) ≤ ENNReal.ofReal (D * r ^ 2))
    (r : ℝ) :
    (S.parabolicZoom y hScale).area.real ((S.parabolicZoom y hScale).preimageBall r) ≤ D * r ^ 2 :=
  S.area_real_preimage_ball_parabolicZoom_le_of_quadratic_bound y hScale hD hArea 0 r

end LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
