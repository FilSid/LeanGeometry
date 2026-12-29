module

import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowthDistance
import Mathlib.Util.AssertNoSorry

open Manifold Set LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : M → ℝ} {a b : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example (hc : RiemannianMetricComplete g)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : M,
      |√(2 * (f x + b) / a) - (riemannianEDistOf g p x).toReal| ≤ C :=
  exists_sqrt_growth_of_real_shrinker hc hf ha hp he hb p

assert_no_sorry LeanGeometry.Kahler.exists_sqrt_growth_of_real_shrinker

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example (hc : RiemannianMetricComplete g)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ B C : ℝ, 0 < C ∧ ∀ x : M, B ≤ f x + b →
      ∃ (γ : ℝ → M) (R : ℝ), γ 0 = p ∧ γ R = x ∧ 1 ≤ R ∧
        ContMDiff 𝓘(ℝ) I ∞ γ ∧ (∀ t ∈ Icc 0 R,
          g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1) ∧
        ∀ t ∈ Icc 1 R, |2 * (f (γ t) + b) / (a * t) - t| ≤ C :=
  exists_long_minimizing_geodesics_of_real_shrinker hc hf ha hp he hb p

assert_no_sorry LeanGeometry.Kahler.exists_long_minimizing_geodesics_of_real_shrinker
