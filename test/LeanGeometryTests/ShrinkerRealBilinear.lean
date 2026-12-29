module

import LeanGeometry.Bridges.Kahler.ShrinkerRealBilinear
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "Idx" => Fin (Module.finrank ℝ E)

example (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i k : Idx) :
    chartRicciTensor g x i k y = chartRealMetric hw.ricci (achart V x) y (b i) (b k) :=
  hw.chartRicciTensor_eq_chartRealMetric hg x hy i k

example (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) :
    ricciFun g x = (realMetricAt hw.ricci x).toLinearMap₁₂ :=
  hw.ricciFun_eq_realMetricAt hg x

example [T3Space X]
    {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ} (hs : IsKahlerRicciShrinker w f a)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (x : X) (u v : TangentSpace J x) :
    ricciFun g x u v + hessFun g f x u v = a * g.inner x u v :=
  hs.real_bilinear_equation hg x u v

-- Use the metric already supplied by the shrinker's completeness hypothesis.
example [T3Space X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a) :
    ∃ g : SmoothRiemannianMetric J X, g.inner = realMetricAt w ∧
      ∀ x (u v : TangentSpace J x), ricciFun g x u v + hessFun g f x u v = a * g.inner x u v := by
  obtain ⟨g, hg, _⟩ := hs.complete
  exact ⟨g, hg, hs.real_bilinear_equation hg⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRicciTensor_eq_chartRealMetric
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.ricciFun_eq_realMetricAt
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.real_bilinear_equation
