module

import LeanGeometry.Geometry.Kahler.HorizontalDerivative
import Mathlib.Util.AssertNoSorry

/-! # Local gradient spans and the differential of the horizontal projection -/

open LeanGeometry.Kahler LinearMap Filter
open scoped Topology

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {U : E → Submodule ℝ E}
    {u : Fin (2 * d) → E → E} {p : E}
    {A : Fin (2 * d) → E →L[ℝ] E} {R : Fin (2 * d) → ℝ}
    (hd : DifferentiableAt ℝ (fun y ↦ (U y).starProjection) p)
    (hu : ∀ i, HasFDerivAt (u i) (A i) p)
    (hspan : ∀ᶠ y in 𝓝 p, Submodule.span ℝ (Set.range (fun i ↦ u i y)) = U y)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric) (hR : ∀ i, 0 ≤ R i)
    (hB : ∀ i, trace ℝ E ((A i).toLinearMap * (A i).toLinearMap) + R i = 0) :
    fderiv ℝ (fun y ↦ (U y).starProjection) p = 0 := by
  refine (hasFDerivAt_zero_starProjection_of_bochner hd hu ?_
    hspan.self_of_nhds.ge hA hR hB).fderiv
  intro i
  filter_upwards [hspan] with y hy
  rw [← hy]
  exact Submodule.subset_span (Set.mem_range_self i)

assert_no_sorry LeanGeometry.Kahler.hasFDerivAt_zero_starProjection_of_bochner
