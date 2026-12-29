module

import LeanGeometry.Bridges.Kahler.GlobalVarianceOrthogonal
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
variable [PreconnectedSpace X]

example (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    {a : ℝ} (ha : 0 < a) (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c})
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hr : ∀ t, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Φ t))
    (hc : ∀ t, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, V) (Φ t))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (hR : ∀ x, let e := achart V x
      fderiv ℝ (S ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = 0)
    (u : FunC) (hu : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u)
    (hl : MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω)) :
    let μ := hw.measureOfVolume Ω
    (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0 :=
  hw.integral_centered_eq_zero_of_gradient_flow f hf ha F hF hg Φ hγ hr hc G hG hscale Ω hi S hS hR u hu hl

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_centered_eq_zero_of_gradient_flow
