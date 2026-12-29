module

import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example [T2Space X] [CompactSpace X] (hs : IsKahlerRicciShrinker w f a)
    {E : X ≃ₜ X} (hp : 1 < orderOf E)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) :=
  hs.not_free_of_compact hp hE hEi hf hi

example [T3Space X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) : SimplyConnectedSpace X :=
  hs.simplyConnectedSpace hR

assert_no_sorry IsKahlerRicciShrinker.not_free_of_compact
assert_no_sorry IsKahlerRicciShrinker.simplyConnectedSpace
