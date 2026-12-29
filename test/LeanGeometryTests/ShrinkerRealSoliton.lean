module

import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "J" => realEuclideanModel n

example (hs : IsKahlerRicciShrinker w f a)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (x : X) (u v : TangentSpace J x) :
    ricciTensor g x u v + hessFun g f x u v = a * g.inner x u v :=
  hs.real_equation hg x u v

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.real_equation
