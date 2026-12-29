module

import LeanGeometry.Bridges.Kahler.GlobalVarianceIBP
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (t u : FunC) (hu : HasCompactSupport (u : X → ℂ)) :
    let μ := hw.measureOfVolume Ω
    let T (x : X) := let e := achart V x
      star (barCoeffs (t ∘ e.val.symm) (e.val x)) ⬝ᵥ hw.chartBarGradient u e (e.val x)
    Integrable T μ ∧ (∫ x, conj (t x) * hw.fiberLaplacian Ω u x ∂μ) = ∫ x, T x ∂μ :=
  hw.integral_fiberLaplacian_mul_of_hasCompactSupport Ω t u hu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberLaplacian_mul_of_hasCompactSupport

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    (u : FunC) (hu : HasCompactSupport (u : X → ℂ)) :
    let μ := hw.measureOfVolume Ω
    let B (x : X) := ‖hw.fiberLaplacian Ω u x‖ ^ 2 +
      (fiberDivergenceOn Ω (hw.fiberBochnerField Ω u) x).re
    Integrable B μ ∧ (∫ x, B x ∂μ) = ∫ x, ‖hw.fiberLaplacian Ω u x‖ ^ 2 ∂μ :=
  hw.integral_fiberBochner_energy_of_hasCompactSupport Ω u hu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberBochner_energy_of_hasCompactSupport
