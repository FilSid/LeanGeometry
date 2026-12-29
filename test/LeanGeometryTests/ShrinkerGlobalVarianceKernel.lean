module

import LeanGeometry.Bridges.Kahler.GlobalVarianceKernel
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory Set
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

variable [SigmaCompactSpace X]

example (hw : IsPositiveForm w)
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (F : FunR) (hF : ∀ c, IsCompact {x | F x ≤ c}) {a : ℝ} (ha : 0 ≤ a)
    (hg : ∀ x, hw.gradientSq F x ≤ 2 * a * F x)
    (g : X → ℂ) (hl : MemLp g 2 (hw.measureOfVolume Ω))
    (h : ∀ t : FunC, HasCompactSupport (t : X → ℂ) →
      (∫ x, conj (g x) * hw.fiberLaplacian Ω t x ∂(hw.measureOfVolume Ω)) = 0) :
    ∃ u : FunC, g =ᵐ[hw.measureOfVolume Ω] (u : X → ℂ) ∧ MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, ℂ) u :=
  hw.exists_holomorphic_ae_of_compact_fiberLaplacian_tests Ω F hF ha hg g hl h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_holomorphic_ae_of_compact_fiberLaplacian_tests
