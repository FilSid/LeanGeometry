module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardPairing
import Mathlib.Util.AssertNoSorry

/-! Parallel fields have unique germs and constant intrinsic pairing. -/

open LeanGeometry.Kahler
open KAWA Filter Set Metric
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w)
    {W Z : X → E} {x : X} (hW : ∀ᶠ y in 𝓝 x, IsParallelAt w W y)
    (hZ : ∀ᶠ y in 𝓝 x, IsParallelAt w Z y) (he : W x = Z x) : W =ᶠ[𝓝 x] Z :=
  hw.eventuallyEq_of_parallelAt hW hZ he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.eventuallyEq_of_parallelAt

example (hw : IsPositiveForm w)
    {W Z : X → E} {U : Set X} (ho : IsOpen U) (hc : IsPreconnected U)
    (hW : ∀ x ∈ U, IsParallelAt w W x) (hZ : ∀ x ∈ U, IsParallelAt w Z x)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    realMetricAt w x (W x) (Z x) = realMetricAt w y (W y) (Z y) :=
  hw.realMetricAt_eq_of_parallelAt ho hc hW hZ hx hy

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.realMetricAt_eq_of_parallelAt
