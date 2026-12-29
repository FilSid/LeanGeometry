module

import LeanGeometry.Bridges.Kahler.ShrinkerRealVariation
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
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
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (h₀ : w 0 = 0) (h₁ : w L = 0) :
    0 ≤ ∫ t in (0 : ℝ)..L, (Module.finrank ℝ E - 1 : ℝ) * (deriv w t) ^ 2 -
      w t ^ 2 * ricciTensor g (γ t)
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) :=
  index_integral_nonneg_of_minimizing g hγ hL hgeo hmin hunit w hw h₀ h₁

assert_no_sorry LeanGeometry.Kahler.index_integral_nonneg_of_minimizing
