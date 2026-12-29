module

import LeanGeometry.Bridges.Kahler.FiberVarianceGluing
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Complex Filter MeasureTheory Set
open scoped ContDiff Manifold ComplexConjugate Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "FunC" => C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯

example {g : X → ℂ}
    (h : ∀ p : X, let a := euclideanChart (achart V p)
      ∃ d : E → ℝ, (∀ y ∈ a.target, 0 < d y) ∧ ContDiffOn ℝ ∞ d a.target ∧
        μ.restrict a.source =
          ((volume.restrict a.target).withDensity (fun y ↦ ENNReal.ofReal (d y))).map a.symm ∧
        ∃ (W : Set E) (r : E → ℂ), IsOpen W ∧ a p ∈ W ∧ W ⊆ a.target ∧
          ContDiffOn ℝ ∞ r W ∧
          (fun y ↦ (d y : ℂ) * conj (g (a.symm y))) =ᵐ[volume.restrict W] r) :
    ∃ u : FunC, g =ᵐ[μ] (u : X → ℂ) :=
  exists_smooth_ae_of_chart_density_of_sigmaCompact h

assert_no_sorry LeanGeometry.Kahler.exists_smooth_ae_of_chart_density_of_sigmaCompact
