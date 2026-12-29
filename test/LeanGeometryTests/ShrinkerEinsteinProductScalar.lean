module

import LeanGeometry.Bridges.Kahler.EinsteinProductScalar
import Mathlib.Util.AssertNoSorry

open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

section RiemannianManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (x : M) (u v w : TangentSpace I x) :
    riemannOp cov x u v w = cov.curvatureTensor x u v w :=
  riemannOp_eq_curvatureTensor cov x u v w

example (g : SmoothRiemannianMetric I M) (x : M) (u v : TangentSpace I x) :
    ricciTensor g x u v = (leviCivitaConnection g).ricciTensor x u v :=
  ricciTensor_eq_leviCivitaConnection_ricciTensor g x u v

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x = g.scalarCurvature x :=
  metricScalarAt_eq_scalarCurvature g x

example {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace N]
    [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (x : M × N) :
    metricScalarAt (g.prod h) x = metricScalarAt g x.1 + metricScalarAt h x.2 :=
  metricScalarAt_prod g h x

example (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ}
    (h : ∀ u v : TangentSpace I x, ricciTensor g x u v = c * g.inner x u v) :
    metricScalarAt g x = (Module.finrank ℝ E : ℝ) * c :=
  metricScalarAt_eq_finrank_mul_of_ricci_eq g x h

example (g : SmoothRiemannianMetric I M) (k : ℕ) {c : ℝ}
    (h : ∀ (x : M) (u v : TangentSpace I x), ricciTensor g x u v = c * g.inner x u v) :
    ∃ b : ℝ, ∀ x : M × EuclideanSpace ℝ (Fin k),
      metricScalarAt (g.prod (euclideanMetric (E := EuclideanSpace ℝ (Fin k)))) x = b :=
  ⟨(Module.finrank ℝ E : ℝ) * c, fun x ↦
    metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq g x (h x.1)⟩

end RiemannianManifold

example (x : EuclideanSpace ℝ (Fin 0)) : metricScalarAt euclideanMetric x = 0 :=
  metricScalarAt_euclideanMetric x

assert_no_sorry riemannOp_eq_curvatureTensor
assert_no_sorry ricciTensor_eq_leviCivitaConnection_ricciTensor
assert_no_sorry metricScalarAt_eq_scalarCurvature
assert_no_sorry metricScalarAt_prod
assert_no_sorry metricScalarAt_euclideanMetric
assert_no_sorry metricScalarAt_eq_finrank_mul_of_ricci_eq
assert_no_sorry metricScalarAt_prod_euclidean_eq_finrank_mul_of_ricci_eq
