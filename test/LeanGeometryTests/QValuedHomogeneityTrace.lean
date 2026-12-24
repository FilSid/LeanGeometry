module

import LeanGeometry.GMT.QValued.DLSHomogeneityTrace
import Mathlib.Util.AssertNoSorry

noncomputable section
namespace LeanGeometryTests.QValuedHomogeneityTrace
open LeanGeometry.QValued TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)
variable {n Q : ℕ} {f a : Source (d+1) → Sym (Source n) Q} {α : ℝ}

example (h : IsDLSHomogeneous f x R α)
    (hR : 0 < R) (hc : ContinuousOn f (ball x R)) (ht : HasSobolevTrace V f a) :
    ∃ g : X → Sym (Source n) Q, EqOn g f (ball x R) ∧ ContinuousOn g (closedBall x R) ∧
      a =ᵐ[dlsBoundaryMeasure V] g ∧ IsDLSHomogeneous g x R α :=
  h.continuous_extension hR hc ht

example (hmin : IsDirMinimizing V f) (hc : ContinuousOn f (ball x R))
    (hR : 0 < R) (hp : ∀ s ∈ Ioo 0 R, 0 < dlsHeight f x s)
    (ht : HasSobolevTrace V f a) :
    (∀ s ∈ Ioo 0 R, dlsFrequency f x s = α) ↔ ∀ᵐ θ : S ∂σ, ∀ r ∈ Ioo 0 R,
      f (x + r • θ.val) = dilate ((r/R)^α) (a (x + R • θ.val)) :=
  dls_formula_3_41_trace hmin hc hR hp ht

assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.continuous_extension
assert_no_sorry LeanGeometry.QValued.IsDLSHomogeneous.ray_trace
assert_no_sorry LeanGeometry.QValued.dls_homogeneous_of_ray_trace
assert_no_sorry LeanGeometry.QValued.dls_formula_3_41_trace

end LeanGeometryTests.QValuedHomogeneityTrace
