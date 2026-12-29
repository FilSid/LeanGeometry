module

import LeanGeometry.Bridges.Kahler.DirectImageGluing
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler MeasureTheory Set Function TopologicalSpace

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure]

example {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g V)
    (hf0 : ∀ x ∈ U, 0 ≤ f x) (hg0 : ∀ x ∈ V, 0 ≤ g x)
    (hu : ν.restrict U = (μ.restrict U).withDensity (ENNReal.ofReal ∘ f))
    (hv : ν.restrict V = (μ.restrict V).withDensity (ENNReal.ofReal ∘ g)) :
    EqOn f g (U ∩ V) :=
  eqOn_inter_of_density hU hV hf hg hf0 hg0 hu hv

example [SecondCountableTopology X]
    (U : ι → Set X) (D : ι → X → ℝ) (ho : ∀ i, IsOpen (U i))
    (hd : ∀ i, ContinuousOn (D i) (U i)) (hp : ∀ i, ∀ x ∈ U i, 0 ≤ D i x)
    (hμ : ∀ i, ν.restrict (U i) = (μ.restrict (U i)).withDensity (ENNReal.ofReal ∘ D i)) :
    ∃ m : X → ℝ, (∀ i, EqOn m (D i) (U i)) ∧
      ν.restrict (⋃ i, U i) = (μ.restrict (⋃ i, U i)).withDensity (ENNReal.ofReal ∘ m) :=
  exists_density_of_open_cover U D ho hd hp hμ

assert_no_sorry LeanGeometry.Kahler.eqOn_inter_of_density
assert_no_sorry LeanGeometry.Kahler.exists_density_of_open_cover
