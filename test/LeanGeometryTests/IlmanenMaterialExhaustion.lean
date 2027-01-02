module

import LeanGeometry.Ilmanen1995.MaterialExhaustion
import Mathlib.Util.AssertNoSorry

/-! # The actual material immersion and its inclusions over a compact set -/

namespace LeanGeometryTests.IlmanenMaterialExhaustion

open LeanGeometry.Ilmanen1995 Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Manifold

local notation "Plane" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Plane)

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

variable [ChartedSpace ℂ X] [T2Space M] [FiniteDimensional ℝ E]
    {ν : ℝ → Measure E} {Q : Set E} {θ : E → ℝ} {G : ℕ} {H : ℕ → M → E} {f : X → E}

example
    {cap : E → ℝ} {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞} :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    IsExcisedMaterialSequence Q cap H f R r K → HasBranchedShrinkerCuts ν Q θ G H f →
    (∀ n, let U := ball (0 : E) (R n) \ ⋃ q ∈ Q, closedBall q (r n q)
      OpenPartsDiffeomorphic ((K n).carrier \ (K n).ambientBoundary) (f ⁻¹' U) ∧
      OpenPartsDiffeomorphic (f ⁻¹' U) (f ⁻¹' (ball 0 (R n) \ Q))) →
    ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
      (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
      IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i := by
  let _ : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
  intro hseq hc hcmp
  exact hseq.exists_material_immersion_exhaustion hc hcmp

example
    (h : HasMatchedMaterialCuts Q H f) (hc : HasBranchedShrinkerCuts ν Q θ G H f) :
    letI : ChartedSpace Plane X := chartedSpacePlaneOfComplex X
    ∃ cap R r K, (∀ q ∈ Q, 0 < cap q) ∧ IsExcisedMaterialSequence Q cap H f R r K ∧
      ∃ (Y : ℕ → Opens M) (V : ℕ → Opens X)
        (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞) (i : ∀ n m, n ≤ m → Y n → Y m),
        IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i :=
  h.exists_material_immersion_exhaustion hc

-- The tower must use the supplied maps, including for its fiber identities.
attribute [local instance low] chartedSpacePlaneOfComplex in
example
    {cap : E → ℝ} {R : ℕ → ℝ} {r : ℕ → E → ℝ} {K : ℕ → CompactSmoothSubsurface M ∞}
    (hseq : IsExcisedMaterialSequence Q cap H f R r K)
    (hc : HasBranchedShrinkerCuts ν Q θ G H f)
    {Y : ℕ → Opens M} {V : ℕ → Opens X} (e : ∀ n, Diffeomorph IP IP (Y n) (V n) ∞)
    (hy : ∀ n, (Y n : Set M) = (K n).carrier \ (K n).ambientBoundary)
    (hz : ∀ n, (V n : Set X) = f ⁻¹' (ball 0 (R n) \ ⋃ q ∈ Q, closedBall q (r n q)))
    (hpunct : ∀ n, OpenPartsDiffeomorphic (f ⁻¹' (ball 0 (R n) \ Q)) (Y n : Set M)) :
    ∃ i : ∀ n m, n ≤ m → Y n → Y m,
      IsMaterialImmersionExhaustion ν Q θ H f R r K Y V e i ∧
      ∀ n m h p, f (e m (i n m h p)).val = f (e n p).val := by
  obtain ⟨i, hi⟩ := hseq.exists_inclusions_of_diffeomorphisms hc e hy hz hpunct
  exact ⟨i, hi, fun n m h p ↦ congrArg f (hi.compatible n m h p)⟩

assert_no_sorry IsExcisedMaterialSequence.exists_inclusions_of_diffeomorphisms
assert_no_sorry IsMaterialImmersionExhaustion
assert_no_sorry IsExcisedMaterialSequence.exists_material_immersion_exhaustion
assert_no_sorry HasMatchedMaterialCuts.exists_material_immersion_exhaustion

end LeanGeometryTests.IlmanenMaterialExhaustion
