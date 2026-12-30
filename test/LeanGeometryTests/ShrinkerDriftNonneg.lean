module

import LeanGeometry.Bridges.Kahler.ShrinkerDriftNonneg
import Mathlib.Util.AssertNoSorry

open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator LeanGeometry.Riemannian
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

example (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g)
    (hf : ∀ x (v : TangentSpace I x), 0 ≤ ricciTensor g x v v + hessFun g f x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x, u x < 0 → u x ^ 2 ≤ D * -(laplacian (leviCivitaConnection g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x))) :
    ∀ x, 0 ≤ u x :=
  nonneg_of_drift_le_neg_sq g f hc hf hu hD hd

assert_no_sorry LeanGeometry.Riemannian.nonneg_of_drift_le_neg_sq
