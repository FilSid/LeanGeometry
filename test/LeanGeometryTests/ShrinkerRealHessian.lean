module

import LeanGeometry.Bridges.Kahler.ShrinkerRealHessian
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → DifferentiableAt ℂ (hw.chartGradient f e) z)
    (x : X) :
    hessFun g f x = (realMetricAt (ddC n X f) x).toLinearMap₁₂ :=
  hw.hessFun_eq_realMetricAt f hg ha x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hessFun_eq_realMetricAt
