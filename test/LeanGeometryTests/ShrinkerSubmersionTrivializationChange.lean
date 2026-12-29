module

import LeanGeometry.Geometry.Kahler.SubmersionTrivializationChange
import Mathlib.Util.AssertNoSorry

open Function KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

local notation "V(" j ")" => (Fin j → ℂ)
local notation "N(" Z ")" => {x // Z x = 0}
local notation "I(" j ")" => 𝓘(ℂ, V(j))

example {n d r : ℕ} {X F : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    [TopologicalSpace F] [ChartedSpace V(r) F] (Z : X → V(d))
    (A : V(d) ≃ₘ^ω⟮I(d), I(d)⟯ V(d)) (T : V(d) × F ≃ₜ X)
    (hbase : ∀ y x, Z (T (y, x)) = y)
    (hT : ContMDiff (I(d).prod I(r)) I(n) ω T)
    (hTi : ContMDiff I(n) (I(d).prod I(r)) ω T.symm) :
    ∃ T' : V(d) × F ≃ₜ X, (∀ y x, (A ∘ Z) (T' (y, x)) = y) ∧
      (∀ y x, T' (A y, x) = T (y, x)) ∧
      ContMDiff (I(d).prod I(r)) I(n) ω T' ∧ ContMDiff I(n) (I(d).prod I(r)) ω T'.symm :=
  exists_relabelled_trivialization Z A T hbase hT hTi

example {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace V(n) X]
    (Z : X → V(d)) (A : V(d) ≃L[ℂ] V(d))
    (ht : ∃ (_ : CompactSpace N(Z)) (_ : ConnectedSpace N(Z))
      (_ : ChartedSpace V(n - d) N(Z)) (_ : IsManifold I(n - d) ω N(Z))
      (b : ↥(closedForms (n - d) N(Z))) (_ : IsPositiveForm b)
      (_ : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(Z) ≃ₜ X),
      (∀ y x, Z (T (y, x)) = y) ∧ (∀ x, T (0, x) = x.val) ∧
      ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm) :
    ∃ (_ : CompactSpace N(A ∘ Z)) (_ : ConnectedSpace N(A ∘ Z))
      (_ : ChartedSpace V(n - d) N(A ∘ Z)) (_ : IsManifold I(n - d) ω N(A ∘ Z))
      (b : ↥(closedForms (n - d) N(A ∘ Z))) (_ : IsPositiveForm b)
      (_ : V(n) ≃L[ℂ] (V(d) × V(n - d))) (T : V(d) × N(A ∘ Z) ≃ₜ X),
      (∀ y x, (A ∘ Z) (T (y, x)) = y) ∧ (∀ x, T (0, x) = x.val) ∧
      ContMDiff (I(d).prod I(n - d)) I(n) ω T ∧ ContMDiff I(n) (I(d).prod I(n - d)) ω T.symm :=
  exists_trivialization_of_linear_equiv (r := n - d) Z A ht

assert_no_sorry LeanGeometry.Kahler.exists_relabelled_trivialization
assert_no_sorry LeanGeometry.Kahler.exists_trivialization_of_linear_equiv
