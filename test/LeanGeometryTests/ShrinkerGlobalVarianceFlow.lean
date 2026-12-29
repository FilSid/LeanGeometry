module

import LeanGeometry.Bridges.Kahler.GlobalVarianceFlow
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate Topology
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hr : ∀ t, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ t))
    (hc : ∀ t, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) (Φ t))
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (hR : ∀ x, let e := achart V x
      fderiv ℝ (S ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = 0)
    (u : FunC) (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u)
    (hl : MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω)) {s : ℝ} (hs : s ≤ 0) :
    let μ := hw.measureOfVolume Ω
    MemLp (u ∘ Φ s) 2 μ ∧
      (∫ x, ‖u (Φ s x) - S x‖ ^ 2 ∂μ) ≤ ∫ x, ‖u x - S x‖ ^ 2 ∂μ :=
  hw.integral_sq_sub_le_of_gradient_flow f hf Φ hγ hr hc Ω hi S hS hR u hu hl hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_sq_sub_le_of_gradient_flow
