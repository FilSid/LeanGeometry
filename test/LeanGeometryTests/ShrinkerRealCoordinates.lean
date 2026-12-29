module

import LeanGeometry.Bridges.Kahler.ShrinkerRealCoordinates
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open scoped Manifold ContDiff Topology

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
    (hy : S y ∈ (chartAt V x).target) (i j : Idx) :
    chartRealConnection w (achart V x) y (b j) (b i) =
      ∑ k, chartChristoffel g x i j k y • b k :=
  hw.chartRealConnection_basis hg x hy i j

example (hw : IsPositiveForm w)
    {g : SmoothRiemannianMetric J X} (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j k l : Idx) :
    chartRiemannTensor g x i j k l y =
      (b).coord l (chartRealCurvature w (achart V x) y (b j) (b k) (b i)) :=
  hw.chartRiemannTensor_eq_realCurvature hg x hy i j k l

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealConnection_basis
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRiemannTensor_eq_realCurvature
