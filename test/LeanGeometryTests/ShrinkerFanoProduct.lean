module

import LeanGeometry.Bridges.Kahler.ShrinkerFanoProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (e : Chart (n - k) N) z, z ∈ e.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val e z ![v, Complex.I • v]) ∧
      (∀ y, hb.positive.scalar y = c) ∧
      (∀ y, complexLaplacian hb.positive F y = a * (n - k : ℕ) - c) ∧
      c = a * (n - k : ℕ) ∧ hb.positive.ricci = a • b ∧
      firstChernClass b hb.positive ∈ kahlerCone (n - k) N ∧
      ∃ C : ℝ, (∀ y, F y = C) ∧ ∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + C :=
  hs.exists_fano_kahler_einstein_product_of_constant_scalar hc

assert_no_sorry IsKahlerRicciShrinker.exists_fano_kahler_einstein_product_of_constant_scalar
