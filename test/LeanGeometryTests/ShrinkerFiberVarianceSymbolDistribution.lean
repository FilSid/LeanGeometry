module

import LeanGeometry.Bridges.Kahler.FiberVarianceSymbolDistribution
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory TopologicalSpace Set
open scoped Distributions ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {ω₀ : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)

example (hw : IsPositiveForm ω₀) (Ω : PositiveVolume n X) (e : Chart n X)
    {f : E → ℂ} (hf : LocallyIntegrableOn f (potentialDomain e ⊤) volume)
    (ht : ∀ (U : Opens E), U ≤ potentialDomain e ⊤ → ∀ η : 𝓓(U, ℝ),
      (∫ x in (U : Set E), hw.chartFiberLaplacian Ω e η x * f x) = 0)
    {p : E} (hp : p ∈ potentialDomain e ⊤) :
    ∃ (W : Set E) (g : E → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ potentialDomain e ⊤ ∧
      ContDiffOn ℝ ∞ g W ∧ f =ᵐ[volume.restrict W] g :=
  hw.exists_smooth_ae_of_chartFiberLaplacian_tests Ω e hf ht hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_smooth_ae_of_chartFiberLaplacian_tests
