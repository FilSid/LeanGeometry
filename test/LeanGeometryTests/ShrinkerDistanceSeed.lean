module

import LeanGeometry.Bridges.Kahler.ShrinkerDistanceSeed
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      (∀ y ∈ K, ∀ v : TangentSpace I y, |ricciTensor g y v v| ≤ C * g.inner y v v) ∧
      (∀ y ∈ K, Real.sqrt (normGradSqFun g f y) ≤ B) :=
  exists_ricci_and_gradient_bounds_on_isCompact g hf hK

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hcomplete : RiemannianMetricComplete g) (O : M) (R : ℝ) :
    ∃ q B : ℝ, 0 ≤ q ∧ 0 ≤ B ∧
      (0 < Module.finrank ℝ E - 1 →
        ∀ y : M, riemannianEDistOf g O y ≤ ENNReal.ofReal R →
          ∀ v : TangentSpace I y,
            -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
              ricciTensor g y v v) ∧
      (∀ y : M, riemannianEDistOf g O y ≤ ENNReal.ofReal R →
        Real.sqrt (normGradSqFun g f y) ≤ B) :=
  exists_ricci_and_gradient_bounds_on_closedEBall g f hcomplete O R

assert_no_sorry LeanGeometry.Kahler.exists_ricci_and_gradient_bounds_on_isCompact
assert_no_sorry LeanGeometry.Kahler.exists_ricci_and_gradient_bounds_on_closedEBall
