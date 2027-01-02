module

import LeanGeometry.Ilmanen1995.SharpCriticalDensity
import Mathlib.Util.AssertNoSorry

namespace LeanGeometryTests.IlmanenSharpCriticalDensity

open LeanGeometry.Ilmanen1995 MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold IP ∞ M] [MeasurableSpace M] [BorelSpace M]

example (S : ProperImmersedSurfaceSlice M E) (A : Set M) (hA : IsClopen A) (y : E)
    (hH : ∀ z, S.meanCurvature z = 0) :
    S.area.real (A ∩ S.position ⁻¹' ball y 1) * ((2 - (1/2))/2) ≤
      S.area.real (A ∩ S.position ⁻¹' ball y 2) * (2/3) := by
  have hh := S.mass_le_clopen_of_small_pairing A hA y (s := 1) (r := 2)
    (η := 1/2) (b := 2) (c := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z _ ↦ by norm_num [hH])
  simpa [hH] using hh

assert_no_sorry ProperImmersedSurfaceSlice.mass_le_clopen_of_small_pairing

end LeanGeometryTests.IlmanenSharpCriticalDensity
