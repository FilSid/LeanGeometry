module

import LeanGeometry.Bridges.Kahler.GlobalVarianceInvariant
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter MeasureTheory Matrix
open scoped Manifold ContDiff ComplexOrder
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
variable [T2Space X]
variable [SigmaCompactSpace X] [PreconnectedSpace X]

example (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c}) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hen : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (G : X → ℝ) (hG : IsCompact {x | G x ≤ 1})
    (hscale : ∀ t x, G (Φ t x) = Real.exp (2 * a * t) * G x)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (h : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := metricMatrix (ricciVolume Ω) e z
      let Q := hw.chartGradient f e z
      P.PosSemidef ∧
      (∀ y, ‖star (barCoeffs (S ∘ e.val.symm) z) ⬝ᵥ y‖ ^ 2 ≤
        R (e.val.symm z) * (star y ⬝ᵥ (P *ᵥ y)).re) ∧
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) z (Complex.I • Q) = 0 ∧
      fderiv ℝ (S ∘ e.val.symm) z (Complex.I • Q) = 0) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_invariant_curvature_slope f hf ha b hen Φ hγ hreg G hG hscale Ω S hS R hR hr h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_invariant_curvature_slope
