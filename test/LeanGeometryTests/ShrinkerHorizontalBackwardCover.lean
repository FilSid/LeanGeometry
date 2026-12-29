module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardCover
import Mathlib.Util.AssertNoSorry

/-! Parallel continuation by a covering with discrete fibers. -/

open LeanGeometry.Kahler
open Filter Set Topology

variable {X : Type*} [TopologicalSpace X] {B : X → Type*}

example    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U : X → Set X) (ho : ∀ a, IsOpen (U a)) (ha : ∀ a, a ∈ U a)
    (E : ∀ a, ∀ x : U a, B a ≃ B x)
    (he : ∀ a b x (hx : x ∈ U a) (hy : x ∈ U b) (v : B a) (u : B b),
      E a ⟨x,hx⟩ v = E b ⟨x,hy⟩ u →
      ∀ᶠ y in 𝓝 x, ∀ (h : y ∈ U a) (g : y ∈ U b), E a ⟨y,h⟩ v = E b ⟨y,g⟩ u)
    (x₀ : X) (v₀ : B x₀) :
    ∃ s : ∀ x, B x, s x₀ = v₀ ∧
      ∀ a x, x ∈ U a → ∃ v : B a, ∀ᶠ y in 𝓝 x,
        ∀ h : y ∈ U a, s y = E a ⟨y,h⟩ v :=
  exists_section_of_locally_constant_transition U ho ha E he x₀ v₀

assert_no_sorry LeanGeometry.Kahler.exists_section_of_locally_constant_transition
