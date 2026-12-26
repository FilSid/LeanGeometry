module

import LeanGeometry.GMT.Rectifiable.SurfacePatches
import LeanGeometry.GMT.Varifold.IntegralSurface
import LeanGeometry.GMT.Varifold.SurfaceVariation
import LeanGeometry.MeanCurvatureFlow.Brakke.SquaredCutoff
import Mathlib.Util.AssertNoSorry

/-! Surface variation uses compactly supported fields. The covering argument
needs strong tangency at every point and no immersed parametrization. -/
open LeanGeometry.Ilmanen1995 MeasureTheory
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (ψ : ℝ) (G H : E) : -(ψ ^ 2) * ‖H‖ ^ 2 + ⟪(2 * ψ) • G, H⟫_ℝ ≤ ‖G‖ ^ 2 :=
  squaredCutoff_firstVariation_le ψ G H

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

example {V : Measure (SurfaceVarifoldPoint E)} (h : IsStationarySurfaceVarifold V)
    (Y : E → E) (hy : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    (∫ q, surfaceVarifoldDivergence Y q ∂V) = 0 := h Y hy hc

example [SecondCountableTopology E] {A : Set E} (hm : MeasurableSet A)
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P) :
    IsCountablySurfaceRectifiable A :=
  isCountablySurfaceRectifiable_of_strong_tangent hm ht

assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.IsIntegralSurfaceVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_add
assert_no_sorry LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.squaredCutoff_firstVariation_le
