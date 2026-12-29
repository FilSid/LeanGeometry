module

import LeanGeometry.Bridges.Kahler.GlobalVarianceEstimate
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Filter MeasureTheory Set
open scoped ContDiff Manifold ComplexOrder ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (ho : ∀ u : X → ℂ, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u →
      MemLp u 2 (hw.measureOfVolume Ω) → let μ := hw.measureOfVolume Ω
        (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_slope_orthogonal Ω F hF ha hg S hS ho R hR hr hpos h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_curvature_slope_orthogonal

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (S : FunC) (hS : MemLp (S : X → ℂ) 2 (hw.measureOfVolume Ω))
    (ho : ∀ u : FunC, MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u →
      MemLp (u : X → ℂ) 2 (hw.measureOfVolume Ω) → let μ := hw.measureOfVolume Ω
        (∫ x, conj (u x) * (S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)) ∂μ) = 0)
    (R : X → ℝ) (hR : Integrable R (hw.measureOfVolume Ω)) (hr : ∀ x, 0 ≤ R x)
    (hpos : ∀ x, let e := achart V x
      (metricMatrix (ricciVolume Ω) e (e.val x)).PosSemidef)
    (h : ∀ x, let e := achart V x
      ∀ v : V, ‖star (barCoeffs (S ∘ e.val.symm) (e.val x)) ⬝ᵥ v‖ ^ 2 ≤
        R x * (star v ⬝ᵥ (metricMatrix (ricciVolume Ω) e (e.val x) *ᵥ v)).re) :
    let μ := hw.measureOfVolume Ω
    (∫ x, ‖S x - (∫ y, S y ∂μ) / (μ.real univ : ℂ)‖ ^ 2 ∂μ) ≤ ∫ x, R x ∂μ :=
  hw.variance_le_of_curvature_slope_smooth_orthogonal Ω F hF ha hg S hS ho R hR hr hpos h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.variance_le_of_curvature_slope_smooth_orthogonal
