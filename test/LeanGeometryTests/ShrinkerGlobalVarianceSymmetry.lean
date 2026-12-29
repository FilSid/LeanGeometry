module

import LeanGeometry.Bridges.Kahler.GlobalVarianceSymmetry
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set Filter MeasureTheory Complex
open scoped Manifold ContDiff ComplexConjugate Topology
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (f : FunR)
    (hf : ∀ c, IsCompact {x | f x ≤ c})
    (Ω : PositiveVolume n X) [IsFiniteMeasure (hw.measureOfVolume Ω)]
    (hi : ∀ x, let e := achart V x
      fderiv ℝ (volumeLogRatio Ω hw.volume ∘ e.val.symm) (e.val x)
        (I • hw.chartGradient f e (e.val x)) = 0)
    (A : ℝ → FunC) (B : ℝ → X → ℂ)
    (hA : Continuous (fun z : ℝ × X ↦ A z.1 z.2))
    (hB : Continuous (Function.uncurry B))
    (hd : ∀ t x, HasDerivAt (fun s ↦ A s x) (B t x) t)
    (hp : ∀ t x, let e := achart V x
      fderiv ℝ (A t ∘ e.val.symm) (e.val x) (I • hw.chartGradient f e (e.val x)) = I * B t x)
    (hb : ∀ K : Set X, IsCompact K → ∃ C : ℝ, ∀ t ≤ 0, ∀ x ∈ K, ‖A t x‖ ≤ C)
    (ha : MemLp (A 0 : X → ℂ) 2 (hw.measureOfVolume Ω)) {s : ℝ} (hs : s ≤ 0) :
    let μ := hw.measureOfVolume Ω
    MemLp (A s : X → ℂ) 2 μ ∧ (∫ x, ‖A s x‖ ^ 2 ∂μ) ≤ ∫ x, ‖A 0 x‖ ^ 2 ∂μ :=
  hw.integral_sq_le_of_gradient_rotation f hf Ω hi A B hA hB hd hp hb ha hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_sq_le_of_gradient_rotation
