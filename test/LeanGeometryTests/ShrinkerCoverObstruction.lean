module

import LeanGeometry.Bridges.Kahler.ShrinkerCoverObstruction
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) (hns : ¬ SimplyConnectedSpace X) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(m) Y)
      (_ : IsManifold I(m) ω Y) (b : ↥(closedForms m Y))
      (F : C^∞⟮𝓘(ℝ, V(m)), Y; ℝ⟯) (hb : IsKahlerRicciShrinker b F a) (E : Y ≃ₜ Y),
      (∀ (g : Chart m Y) z, z ∈ g.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      Nat.Prime (orderOf E) ∧ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) ∧
      (∀ (i : ℕ) y, F ((E ^ i) y) = F y) ∧
      (∀ i : ℕ, ContMDiff I(m) I(m) ω (E ^ i) ∧ ContMDiff I(m) I(m) ω (E ^ i).symm) ∧
      ∀ (i : ℕ) (e q : Chart m Y) z, z ∈ e.val.target →
        (E ^ i) (e.val.symm z) ∈ q.val.source →
        let H := q.val ∘ (E ^ i) ∘ e.val.symm
        ContDiffAt ℂ ω H z ∧ ∀ u v, b.val e z ![u,v] =
          b.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v] :=
  hs.exists_free_compact_action_of_not_simplyConnected hR hns

assert_no_sorry IsKahlerRicciShrinker.exists_free_compact_action_of_not_simplyConnected
