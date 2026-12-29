module

import LeanGeometry.Bridges.Kahler.ShrinkerKahlerRigidity
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {c : ℝ}

example (hs : IsKahlerRicciShrinker w f 1) (hc : ∀ x, hs.positive.scalar x = c) :
    ∃ k : ℕ, k ≤ n ∧ (c + (k : ℝ) = (n : ℝ)) ∧
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (hb : IsKahlerRicciShrinker b F 1)
      (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N) (C : ℝ),
      IsHolomorphicProduct w b σ φ ∧
      (∀ y : N, hb.positive.scalar y = c ∧
        complexLaplacian hb.positive F y = (n : ℝ) - (k : ℝ) - c ∧
        complexLaplacian hb.positive F y = 0 ∧ F y = C) ∧
      hb.positive.ricci = b ∧
      (∀ (e : Chart (n - k) N) z, z ∈ e.val.target →
        ∀ v, 0 ≤ hb.positive.ricci.val e z ![v, Complex.I • v]) ∧
      (∀ x, f x = (1 / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + C) := by
  obtain ⟨k, hk, N, t, T, hm, hconn, A, hN, b, F, σ, φ, hb, hφ, hRic, hscalar,
    htrace, hdim, he, ⟨C, hC⟩, hpot⟩ := hs.exists_kahler_einstein_product hc
  rw [one_mul, Nat.cast_sub hk] at hdim
  refine ⟨k, hk, eq_sub_iff_add_eq.mp hdim, N, t, T, hm, hconn, A, hN, b, F, hb, σ, φ,
    C, hφ, ?_, he.trans (one_smul _ _), hRic, ?_⟩
  · intro y
    have ht := htrace y
    rw [one_mul, Nat.cast_sub hk] at ht
    refine ⟨hscalar y, ht, ?_, hC y⟩
    rw [ht, hdim, sub_self]
  · intro x
    rw [hpot, hC]

assert_no_sorry IsKahlerRicciShrinker.exists_kahler_einstein_product
#print axioms IsKahlerRicciShrinker.exists_kahler_einstein_product
#print axioms einstein_of_constant_scalar
#print axioms metricTrace_eq_zero_of_constant_of_exact
#print axioms IsHolomorphicProduct.scalar_eq
