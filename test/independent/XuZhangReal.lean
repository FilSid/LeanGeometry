module

import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]
  {w : ↥(closedForms n X)}
local notation "Vec" => (Fin n → ℂ)
local notation "SmoothR" => C^∞⟮𝓘(ℝ, Vec), X; ℝ⟯

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
attribute [local instance] realEuclideanModel_manifold
variable [T3Space X] {a : ℝ} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} (hs : IsKahlerRicciShrinker w f a)

theorem canonicalRealEquation (x : X) (u v : TangentSpace (realEuclideanModel n) x) :
    let g : SmoothRiemannianMetric (realEuclideanModel n) X := realMetricOfPositive w hs.positive
    ricciTensor g x u v + hessFun g f x u v = a * g.inner x u v :=
  hs.real_equation (realMetricOfPositive_inner w hs.positive) x u v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.real_equation

#print axioms LeanGeometry.Kahler.IsKahlerRicciShrinker.real_equation
#print axioms KAWA.realMetricOfPositive_inner
#print axioms canonicalRealEquation
assert_no_sorry canonicalRealEquation
