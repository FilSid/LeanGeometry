module

import LeanGeometry.Geometry.Kahler.FiberVarianceSymbol
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Matrix TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ω₀ : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "Second" => ((Fin n × Fin n × Fin 4) × Bool)
local notation "Drift" => ((Fin n × Bool) × Bool)

example (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X) (η : E → ℝ) (x : E) :
    let z := (euclideanModelEquiv n).symm x
    let φ := ofRealCLM ∘ η ∘ euclideanModelEquiv n
    let A := (metricMatrix ω₀ e z)⁻¹
    hw.chartFiberLaplacian Ω e η x = -((A * complexLeviMatrix φ z).trace +
      holomorphicPart (fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z)
        (A *ᵥ barCoeffs φ z)) := rfl

example (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X)
    {p : E} (hp : p ∈ potentialDomain e ⊤) :
    ∃ (W : Opens E) (v : Second → E) (a : Second → E → ℝ)
        (w : Drift → E) (b : Drift → E → ℝ) (d : Drift → ℂ),
      p ∈ W ∧ W ≤ potentialDomain e ⊤ ∧ (∀ i, ContDiff ℝ ∞ (a i)) ∧
        (∀ j, ContDiff ℝ ∞ (b j)) ∧
        (∀ x ∈ W, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, a i x * ⟪v i, ξ⟫ ^ 2) ∧
        ∀ (η : E → ℝ), ContDiff ℝ ∞ η → ∀ x ∈ W,
          -hw.chartFiberLaplacian Ω e η x =
            ((∑ i, a i x * fderiv ℝ (fun y ↦ fderiv ℝ η y (v i)) x (v i) : ℝ) : ℂ) +
              ∑ j, d j * ((b j x * fderiv ℝ η x (w j) : ℝ) : ℂ) :=
  hw.exists_fiberLaplacian_directional_coefficients Ω e hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartFiberLaplacian
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_fiberLaplacian_directional_coefficients
