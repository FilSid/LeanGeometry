module

import LeanGeometry.Analysis.MomentLevel
import Mathlib.Util.AssertNoSorry

open LeanGeometry Function Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : X → E}

example {f : X → Y} (hf : IsClosedMap f)
    (hfib : ∀ y, IsPreconnected (f ⁻¹' {y})) {S : Set Y} (hS : IsPreconnected S)
    (hsub : S ⊆ range f) : IsPreconnected (f ⁻¹' S) :=
  isPreconnected_preimage_of_isClosedMap hf hfib hS hsub

assert_no_sorry LeanGeometry.isPreconnected_preimage_of_isClosedMap

example (hμ : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (y : Y) :
    ∃ U, y ∈ U ∧ TauCeti.IsConvexChart (μ ∘ p) U :=
  exists_isConvexChart_comp_of_isLocalHomeomorph hμ hp y

assert_no_sorry LeanGeometry.exists_isConvexChart_comp_of_isLocalHomeomorph

example [T2Space X] [ConnectedSpace X]
    [FiniteDimensional ℝ E] (hproper : IsProperMap μ)
    (hloc : ∀ x, ∃ U, x ∈ U ∧ TauCeti.IsConvexChart μ U) (L : E →ₗ[ℝ] ℝ) (t : ℝ) :
    IsPreconnected {x | L (μ x) = t} :=
  isPreconnected_level_of_isConvexChart hproper hloc L t

assert_no_sorry LeanGeometry.isPreconnected_level_of_isConvexChart

example [T2Space Y] [ConnectedSpace Y]
    [FiniteDimensional ℝ E] (hproper : IsProperMap μ)
    (hloc : ∀ x, ∀ W ∈ 𝓝 x, ∃ U ⊆ W, x ∈ U ∧ TauCeti.IsConvexChart μ U)
    {p : Y → X} (hp : IsLocalHomeomorph p) (hpc : IsProperMap p)
    (L : E →ₗ[ℝ] ℝ) (t : ℝ) :
    IsPreconnected {y | L (μ (p y)) = t} :=
  isPreconnected_level_comp_of_isConvexChart hproper hloc hp hpc L t

assert_no_sorry LeanGeometry.isPreconnected_level_comp_of_isConvexChart
