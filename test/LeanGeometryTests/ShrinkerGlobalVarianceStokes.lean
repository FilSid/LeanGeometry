module

import LeanGeometry.Bridges.Kahler.FiberVarianceStokes
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [T2Space X] [SigmaCompactSpace X]

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) :
    (hw.measureOfVolume Ω).IsOpenPosMeasure :=
  hw.measureOfVolume_isOpenPosMeasure_of_sigmaCompact Ω

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_isOpenPosMeasure_of_sigmaCompact

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsLocallyFiniteMeasure (hw.measureOfVolume Ω)]
    {Z : Chart n X → V → V} (hZ : IsSmoothChartField Z)
    {K : Set X} (hK : IsCompact K)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target → e.val.symm z ∉ K → Z e z = 0) :
    Integrable (fiberDivergenceOn Ω Z) (hw.measureOfVolume Ω) ∧
      (∫ x, fiberDivergenceOn Ω Z x ∂(hw.measureOfVolume Ω)) = 0 :=
  hw.integral_fiberDivergence_of_support_subset Ω hZ hK hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_fiberDivergence_of_support_subset
