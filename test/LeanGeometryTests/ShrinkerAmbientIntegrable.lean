module

import LeanGeometry.Geometry.Kahler.AmbientIntegrable
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open MeasureTheory Filter Set
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] {μ : Measure X}

example {j : X → Y} {K : Set Y} (hk : IsCompact K)
    {D : X → ℝ} (hs : ∀ x, D x ≠ 0 → j x ∈ K)
    (hi : ∀ y ∈ K, IntegrableAtFilter D (comap j (𝓝 y)) μ) :
    Integrable D μ := by
  exact integrable_of_ambient_support hk hs hi

assert_no_sorry LeanGeometry.Kahler.integrable_of_ambient_support

example {D : X → ℝ} (hi : Integrable D μ)
    {U : Set X} (hs : ∀ x, D x ≠ 0 → x ∈ U) (hU : MeasurableSet U)
    {ψ : X → ℝ} (hm : AEStronglyMeasurable ψ (μ.restrict U))
    {B : ℝ} (hb : ∀ x ∈ U, |ψ x| ≤ B) :
    Integrable (fun x ↦ ψ x * D x) μ := by
  exact integrable_mul_of_support hi hs hU hm hb

assert_no_sorry LeanGeometry.Kahler.integrable_mul_of_support
