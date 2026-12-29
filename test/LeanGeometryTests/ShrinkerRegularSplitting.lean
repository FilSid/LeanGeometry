module

import LeanGeometry.Bridges.Kahler.ShrinkerRegularSplitting
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Set MeasureTheory
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n - d) Y) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      ∀ x, f x = (a / 2) * ∑ j, ‖(φ x).1 j‖ ^ 2 + F (φ x).2 :=
  hs.exists_product_via_regular_fibers hR

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧
      ∀ v : V(n), v ≠ 0 → 0 < hs.positive.ricci.val e z ![v, Complex.I • v]) :
    CompactSpace X :=
  hs.compactSpace_via_regular_fibers hR hp

assert_no_sorry IsKahlerRicciShrinker.exists_product_via_regular_fibers
assert_no_sorry IsKahlerRicciShrinker.compactSpace_via_regular_fibers
