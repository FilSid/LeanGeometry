module

import LeanGeometry.Geometry.Kahler.FiberVarianceLocalization
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Matrix Filter Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example [T2Space X] (e : Chart n X) {φ : V → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.val.target) :
    ∃ u : FunC,
      (∀ z ∈ e.val.target, (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z] φ) ∧
      (∀ x ∉ e.val.symm '' tsupport φ, (u : X → ℂ) =ᶠ[𝓝 x] 0) :=
  exists_chart_test e hφ hc hs

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    (u : FunC) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) {φ : V → ℂ}
    (h : (u : X → ℂ) ∘ e.val.symm =ᶠ[𝓝 z] φ) :
    hw.fiberLaplacian Ω u (e.val.symm z) =
      -(((metricMatrix w e z)⁻¹ * complexLeviMatrix φ z).trace +
        holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
          ((metricMatrix w e z)⁻¹ *ᵥ barCoeffs φ z)) :=
  hw.fiberLaplacian_apply_of_eventuallyEq Ω u e hz h

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) {u : FunC} {x : X}
    (h : (u : X → ℂ) =ᶠ[𝓝 x] 0) :
    hw.fiberLaplacian Ω u x = 0 :=
  hw.fiberLaplacian_eq_zero_of_eventuallyEq_zero Ω h

assert_no_sorry LeanGeometry.Kahler.exists_chart_test
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberLaplacian_apply_of_eventuallyEq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fiberLaplacian_eq_zero_of_eventuallyEq_zero
