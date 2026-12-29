module

import LeanGeometry.Bridges.Kahler.FiberVarianceRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Distribution TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff Topology Manifold

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]

example {f : X → ℂ}
    (hl : ∀ x, ∃ (W : Set X) (g : X → ℂ), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g W ∧ f =ᵐ[μ.restrict W] g) :
    ∃ g : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯, f =ᵐ[μ] (g : X → ℂ) :=
  exists_smooth_ae_of_local_of_sigmaCompact hl

assert_no_sorry LeanGeometry.Kahler.exists_smooth_ae_of_local_of_sigmaCompact
