module

import LeanGeometry.Ilmanen1995.ConeBoundaryMajorant
import LeanGeometry.Ilmanen1995.ConePhaseIntegral
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenConeBoundaryMajorant

open LeanGeometry.Ilmanen1995 LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice
open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace

local notation "Plane" => ℝ × ℝ

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : ProperImmersedSurfaceSlice M E} {y : E} {r : ℝ}

theorem cone_boundary_test
    (K : S.RadialCoareaKernel y 1) (hr : 1 < r)
    (hFull : S.position ⁻¹' Metric.sphere y r ⊆ ⋃ j, (K.chart j).source)
    (hReg : ∀ j x, x ∈ (S.charts j).source → ‖S.position x-y‖^2 = r^2 →
      fderiv ℝ (fun z ↦ ‖S.position (S.inverse j z)-y‖^2) (S.charts j x) ≠ 0)
    (hInt : Integrable (S.radialCurvatureMajorant y K.gradient) (K.exteriorSlice r))
    (d : ConnectedComponents ↥(S.position ⁻¹' Metric.closedBall y r))
    {δ : ℝ} (hcost : (∫ x in materialComponent d, S.radialCurvatureMajorant y K.gradient x
      ∂K.exteriorSlice r) ≤ 2 * Real.pi + δ) :
    ∀ z ∈ Metric.ball y r,
      IntegrableOn (fun x ↦ |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2)) (materialComponent d) (K.exteriorSlice r) ∧
      (∫ x in materialComponent d, |⟪K.gradient x,S.position x-z⟫_ℝ| /
        (‖K.gradient x‖ * ‖S.position x-z‖^2) ∂K.exteriorSlice r) ≤ 2 * Real.pi + δ := by
  intro z hz
  obtain ⟨hi,hle⟩ := K.cone_projection_boundary_majorant hr hFull hReg hInt d z hz
  exact ⟨hi,hle.trans hcost⟩

assert_no_sorry exists_nativeSphereCyclic_traces
assert_no_sorry exists_nativeSphereFenchel_traces
assert_no_sorry hasDerivAt_curve_radial_projection
assert_no_sorry norm_deriv_curve_radial_projection
assert_no_sorry deriv_angle_add_radial_speed_le
assert_no_sorry continuousOn_curve_radial_speed
assert_no_sorry angle_change_add_spherical_length_le_total_curvature
assert_no_sorry spherical_length_le_total_curvature
assert_no_sorry spherical_length_le_cyclic_piecewise_curvatureVector
assert_no_sorry conormal_flux_le_curve_radial_speed
assert_no_sorry RadialCoareaKernel.inner_deriv_eq_zero_of_sphere
assert_no_sorry cone_integral_le_of_cyclic_traces
assert_no_sorry RadialCoareaKernel.cone_projection_boundary_majorant
assert_no_sorry cone_boundary_test

end LeanGeometryTests.IlmanenConeBoundaryMajorant
