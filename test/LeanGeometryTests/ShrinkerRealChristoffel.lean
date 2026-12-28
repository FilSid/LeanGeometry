module

import LeanGeometry.Bridges.Kahler.ShrinkerRealChristoffel
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel
open scoped Manifold ContDiff Topology Matrix

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "b" => chartModelBasis E
local notation "Idx" => Fin (Module.finrank ℝ E)

example {g : SmoothRiemannianMetric J X}
    (hg : g.inner = realMetricAt w) (x : X) {y : E}
    (hy : S y ∈ (chartAt V x).target) (i j : Idx) (p : E) :
    ∑ k, chartChristoffel g x i j k y * chartRealMetric w (achart V x) y p (b k) =
      1 / 2 * chartKoszul w (achart V x) y (b i) (b j) p :=
  chartChristoffel_pairing hg x hy i j p

assert_no_sorry LeanGeometry.Kahler.chartGramOnE_eq_realMetric
assert_no_sorry LeanGeometry.Kahler.chartChristoffel_pairing
