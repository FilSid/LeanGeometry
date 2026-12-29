module

import LeanGeometry.Bridges.Kahler.LocalIsometryScalar
import Mathlib.Util.AssertNoSorry

/-! # Scalar curvature under a local isometry with different manifold models -/

open LeanGeometry.Kahler
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

example (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (F : M → N) (hf : IsLocalDiffeomorph I J ∞ F)
    (hi : ∀ x (u v : TangentSpace I x),
      g.inner x u v = h.inner (F x) (mfderiv I J F x u) (mfderiv I J F x v)) (x : M) :
    metricScalarAt g x = metricScalarAt h (F x) :=
  metricScalarAt_eq_of_local_isometry g h F hf hi x

assert_no_sorry LeanGeometry.Kahler.metricScalarAt_eq_of_local_isometry
