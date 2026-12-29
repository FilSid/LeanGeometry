module

import LeanGeometry.Geometry.Kahler.CompactProduct
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold 𝓘(ℂ, V(n)) ω X]

example (w : ↥(closedForms n X)) :
    ∃ (σ : Fin n ≃ Fin 0 ⊕ Fin n) (φ : X ≃ₜ V(0) × X),
      IsHolomorphicProduct w w σ φ ∧ ∀ x, (φ x).2 = x :=
  IsHolomorphicProduct.zero_left w

example [T3Space X] [CompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hr : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : V(n),
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (σ : Fin n ≃ Fin 0 ⊕ Fin n) (φ : X ≃ₜ V(0) × X),
      IsHolomorphicProduct w w σ φ ∧ (∀ x, (φ x).2 = x) ∧ CompactSpace X ∧
      ∃ hn : IsKahlerRicciShrinker w f a, ∀ (g : Chart n X) z,
        z ∈ g.val.target → ∀ v : V(n),
          0 ≤ hn.positive.ricci.val g z ![v, Complex.I • v] :=
  hs.compact_product hr

-- Both the source and the two factors have complex dimension zero.
example :
    ∃ (σ : Fin 0 ≃ Fin 0 ⊕ Fin 0) (φ : V(0) ≃ₜ V(0) × V(0)),
      IsHolomorphicProduct (0 : ↥(closedForms 0 V(0))) 0 σ φ ∧ ∀ x, (φ x).2 = x :=
  IsHolomorphicProduct.zero_left 0

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.zero_left
assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.compact_product
