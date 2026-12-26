module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Induced

/-!
# Riemannian metrics

Use Mathlib's tangent-space metric on a real inner product space and its
identification with the ambient norm via `norm_tangentSpace_vectorSpace`.
For an explicit smooth metric, Qin's `DifferentialGeometry.SmoothRiemannianMetric`
and `DifferentialGeometry.metric_inner_self_nonneg` work directly with its fiberwise form.
TauCeti supplies the induced metric of an immersion and the first variation of
curve energy with fixed endpoints.
-/
