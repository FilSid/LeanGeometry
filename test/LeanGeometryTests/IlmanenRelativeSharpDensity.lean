module

import LeanGeometry.Ilmanen1995.RelativeSharpDensity
import LeanGeometry.Ilmanen1995.SharpClopenDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenRelativeSharpDensity

open LeanGeometry.Ilmanen1995 MeasureTheory Set
open scoped ContDiff Manifold ENNReal

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (ℝ × ℝ) M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {y : E} {R : ℝ} (S : RelativeImmersedSurfaceSlice M E y R)

example (hR : 1 < R) :
    ∀ x, S.position x ∈ Metric.ball y 1 →
      ENNReal.ofReal Real.pi ≤ S.area (connectedComponent x) / ENNReal.ofReal ((R-1)^2) +
      ENNReal.ofReal (1/8) * (∫⁻ z in connectedComponent x,
        ENNReal.ofReal (‖S.meanCurvature z‖^2) ∂S.area) :=
  S.sharp_density_le_component hR

example [MeasurableSpace E] [BorelSpace E] (T : ProperImmersedSurfaceSlice M E)
    (x : M) (hR : 0 < R) :
    Real.pi ≤ T.area.real (T.position ⁻¹' Metric.ball (T.position x) R) / R^2 +
      (∫ z in T.position ⁻¹' Metric.ball (T.position x) R, ‖T.meanCurvature z‖^2 ∂T.area) / 8 := by
  simpa only [univ_inter] using T.sharp_density_le_clopen univ isClopen_univ (mem_univ x) hR

assert_no_sorry ProperImmersedSurfaceSlice.sharp_density_le_clopen
assert_no_sorry RelativeImmersedSurfaceSlice.sharp_density_le_clopen
assert_no_sorry RelativeImmersedSurfaceSlice.sharp_density_le_component

end LeanGeometryTests.IlmanenRelativeSharpDensity
