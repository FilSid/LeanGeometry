module

import LeanGeometry.Bridges.Kahler.ShrinkerRealGrowth
import Mathlib.Util.AssertNoSorry

open Manifold Set LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b : ℝ} (ha : 0 < a) (hp : ∀ x, 0 < f x + b)
    (he : ∀ x (v : TangentSpace I x), ricciTensor g x v v + hessFun g f x v v =
      a * g.inner x v v)
    (hb : ∀ (γ : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ) I γ t →
      g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ → M) (L : ℝ), γ 0 = p → 0 ≤ L →
      ContMDiff 𝓘(ℝ) I ∞ γ → IsGeodesicOn g γ (Icc 0 L) →
      (∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 L) →
        η 0 = γ 0 → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L) →
      (∀ t ∈ Icc 0 L,
        g.inner (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) = 1) →
      (∀ t ∈ Icc 0 L, |√(2 * (f (γ t) + b) / a) - t| ≤ C) ∧
      ∀ t ∈ Icc 1 L, |2 * (f (γ t) + b) / (a * t) - t| ≤ C :=
  exists_growth_on_minimizing_geodesics g hf ha hp he hb p

assert_no_sorry LeanGeometry.Kahler.exists_growth_on_minimizing_geodesics
