module

import LeanGeometry.Bridges.Kahler.FiberVarianceRepresentative
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler Distribution TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff Topology Manifold

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V" => (Fin n → ℂ)

example {U : Opens E} {f : E → ℂ} (hf : LocallyIntegrableOn f U volume)
    {x : E} (hx : x ∈ U) (h : x ∉ (ofFun U f volume ⊤).singularSupport) :
    ∃ (W : Set E) (g : E → ℂ), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ g W ∧ f =ᵐ[volume.restrict W] g :=
  exists_smooth_ae_of_notMem_singularSupport hf hx h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]

example {f : X → ℂ}
    (hl : ∀ x, ∃ (W : Set X) (g : X → ℂ), IsOpen W ∧ x ∈ W ∧
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ g W ∧ f =ᵐ[μ.restrict W] g) :
    ∃ g : C^∞⟮𝓘(ℝ, V), X; 𝓘(ℝ, ℂ), ℂ⟯, f =ᵐ[μ] (g : X → ℂ) :=
  exists_smooth_ae_of_local hl

assert_no_sorry LeanGeometry.Kahler.exists_smooth_ae_of_notMem_singularSupport
assert_no_sorry LeanGeometry.Kahler.exists_smooth_ae_of_local
