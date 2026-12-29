module

import LeanGeometry.Topology.ShrinkerCoverTopology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Util.AssertNoSorry

open LeanGeometry

universe u

example (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    (X : Type u) [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [ConnectedSpace X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : LocallyPathConnectedSpace Y) (_ : SimplyConnectedSpace Y) (p : Y → X),
      IsCoveringMap p ∧ Function.Surjective p :=
  exists_simplyConnected_cover_of_chartedSpace E X

assert_no_sorry LeanGeometry.exists_simplyConnected_cover_of_chartedSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

example [T1Space X] {Z : Type*} [TopologicalSpace Z] {f : X → Z}
    (hp : IsCoveringMap p) (hf : IsProperMap (f ∘ p)) (x : X) :
    Finite (p ⁻¹' {x}) :=
  finite_fiber_of_isProperMap_comp hp hf x

assert_no_sorry LeanGeometry.finite_fiber_of_isProperMap_comp

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

example (hp : IsCoveringMap p) (hfin : ∀ x, Finite (p ⁻¹' {x}))
    (h : ¬ Function.Injective p) :
    ∃ d : Y ≃ₜ Y, (∀ y, p (d y) = p y) ∧ Nat.Prime (orderOf d) ∧
      ∀ k : ℕ, ¬ orderOf d ∣ k → ∀ y, (d ^ k) y ≠ y :=
  exists_prime_order_deck_of_not_injective hp hfin h

assert_no_sorry LeanGeometry.exists_prime_order_deck_of_not_injective

example [T1Space X] {Z : Type*} [TopologicalSpace Z] {f : X → Z}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (hf : IsProperMap (f ∘ p))
    (hdeck : ∀ d : Y ≃ₜ Y, (∀ y, p (d y) = p y) → Nat.Prime (orderOf d) →
      (∀ k : ℕ, ¬ orderOf d ∣ k → ∀ y, (d ^ k) y ≠ y) → False) :
    SimplyConnectedSpace X :=
  simplyConnectedSpace_of_no_prime_order_deck hp hs hf hdeck

assert_no_sorry LeanGeometry.simplyConnectedSpace_of_no_prime_order_deck

-- Specialize to a complex chart model without changing universes.
example {n : ℕ} (M : Type u) [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
    [T3Space M] [ConnectedSpace M] :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : LocallyPathConnectedSpace N) (_ : SimplyConnectedSpace N) (q : N → M),
      Continuous q ∧ IsCoveringMap q ∧ Function.Surjective q := by
  obtain ⟨N, t, h₃, hl, hc, q, hq, hs⟩ :=
    exists_simplyConnected_cover_of_chartedSpace (Fin n → ℂ) M
  exact ⟨N, t, h₃, hl, hc, q, hq.continuous, hq, hs⟩
