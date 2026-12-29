module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransfer
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}

local instance : MeasurableSpace X := borel X
local notation "FunC" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X)
    {u : FunC} (hu : HasCompactSupport (u : X → ℂ)) : HasCompactSupport (hw.fiberLaplacian Ω u) :=
  hw.hasCompactSupport_fiberLaplacian Ω hu

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasCompactSupport_fiberLaplacian

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (g : X → ℂ) (hg : MemLp g 2 (hw.measureOfVolume Ω))
    (ht : ∀ u : FunC, HasCompactSupport (u : X → ℂ) →
      (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) :
    ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) :=
  hw.exists_smooth_ae_of_compact_fiberLaplacian_tests Ω g hg ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_smooth_ae_of_compact_fiberLaplacian_tests
