module

import LeanGeometry.Bridges.Kahler.FiberVarianceTransfer
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA MeasureTheory
open scoped ContDiff Manifold ComplexConjugate

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)}

local instance : MeasurableSpace X := borel X
local notation "FunC" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℂ), ℂ⟯

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) :
    ∀ g : X → ℂ, MemLp g 2 (hw.measureOfVolume Ω) →
      (∀ u, (∫ x, conj (g x) * hw.fiberLaplacian Ω u x ∂(hw.measureOfVolume Ω)) = 0) →
      ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) :=
  hw.exists_smooth_ae_of_fiberLaplacian_tests Ω

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_smooth_ae_of_fiberLaplacian_tests
