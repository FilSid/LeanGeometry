module

import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}

example (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric (realEuclideanModel n) X} (hg : g.inner = realMetricAt w) (x : X) :
    metricScalarAt g x = 2 * hw.scalar x :=
  hw.metricScalarAt_eq_two_mul_scalar hg x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.metricScalarAt_eq_two_mul_scalar
