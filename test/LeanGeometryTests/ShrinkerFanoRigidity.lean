module

import LeanGeometry.Bridges.Kahler.ShrinkerFanoRigidity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

example
    {k m : ℕ} {N : Type u} [TopologicalSpace N] [T3Space N]
    [ChartedSpace V(m) N] [IsManifold I(m) ω N] {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    (he : hb.ricci = c • b) : IsRigid (realMetricOfPositive w hw) :=
  h.isRigid_of_einstein hw hb he

variable [T3Space X] [ConnectedSpace X]

example (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = c) : IsRigid (realMetricOfPositive w hs.positive) :=
  hs.isRigid_of_constant_scalar hc

example (hs : IsKahlerRicciShrinker w f a) :
    IsRigid (realMetricOfPositive w hs.positive) ↔ ∃ c : ℝ, ∀ x, hs.positive.scalar x = c :=
  hs.isRigid_iff_constant_scalar

example (hs : IsKahlerRicciShrinker w f a)
    (hr : IsRigid (realMetricOfPositive w hs.positive)) : SimplyConnectedSpace X :=
  hs.simplyConnectedSpace_of_isRigid hr

example
    (hs : IsKahlerRicciShrinker w f a) (hr : IsRigid (realMetricOfPositive w hs.positive))
    {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {G : Type*} [Group G]
    [MulAction G Y] {q : Y → X} (hq : IsQuotientCoveringMap q G) : Subsingleton G :=
  hs.subsingleton_of_isRigid_of_quotientCovering hr hq

example
    (hs : IsKahlerRicciShrinker w f a) :
    IsRigid (realMetricOfPositive w hs.positive) ↔
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ hb.ricci = a • b ∧
      firstChernClass b hb ∈ kahlerCone (n - k) N ∧
      ∃ C : ℝ, ∀ x, f x = (a / 2) * ∑ i, ‖(φ x).1 i‖ ^ 2 + C :=
  hs.isRigid_iff_exists_fano_kahler_einstein_product

assert_no_sorry IsHolomorphicProduct.isRigid_of_einstein
assert_no_sorry IsKahlerRicciShrinker.isRigid_of_constant_scalar
assert_no_sorry IsKahlerRicciShrinker.isRigid_iff_constant_scalar
assert_no_sorry IsKahlerRicciShrinker.simplyConnectedSpace_of_isRigid
assert_no_sorry IsKahlerRicciShrinker.subsingleton_of_isRigid_of_quotientCovering
assert_no_sorry IsKahlerRicciShrinker.isRigid_iff_exists_fano_kahler_einstein_product
