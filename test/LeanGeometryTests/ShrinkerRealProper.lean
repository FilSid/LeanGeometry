module

import LeanGeometry.Bridges.Kahler.ShrinkerRealProper
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example {g : SmoothRiemannianMetric I M}
    (hc : RiemannianMetricComplete g) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b : ℝ} (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) :
    IsProperMap f :=
  isProperMap_of_real_shrinker hc hf ha hp he hb

assert_no_sorry LeanGeometry.Kahler.isProperMap_of_real_shrinker
