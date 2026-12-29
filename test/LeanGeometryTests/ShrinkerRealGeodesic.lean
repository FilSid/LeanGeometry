module

import LeanGeometry.Bridges.Kahler.ShrinkerRealGeodesic
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {γ : ℝ → M} {L : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
example [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hL : 0 < L)
    (hgeo : IsGeodesicOn g γ (Icc 0 L))
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → Curve.arcLength g γ 0 L ≤ Curve.arcLength g η 0 L)
    (hunit : ∀ t ∈ Icc 0 L,
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 1)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b A : ℝ} (ha : 0 < a)
    (hp : ∀ t ∈ Icc 0 L, 0 < f (γ t) + b)
    (hb : ∀ t ∈ Icc 0 L, (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b))
    (he : ∀ t ∈ Icc 0 L, let v := mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
      ricciTensor g (γ t) v v + hessFun g f (γ t) v v = a)
    (h₀ : f (γ 0) + b ≤ A) (h₁ : f (γ L) + b ≤ A) :
    a * L ^ 2 ≤ 2430 * ((Module.finrank ℝ E - 1 : ℝ) + 4 * A) :=
  sq_length_le_of_minimizing_geodesic g hγ hL hgeo hmin hunit hf ha hp hb he h₀ h₁

assert_no_sorry LeanGeometry.Kahler.sq_length_le_of_minimizing_geodesic
