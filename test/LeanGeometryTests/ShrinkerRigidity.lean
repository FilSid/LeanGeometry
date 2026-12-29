module

import LeanGeometry.Bridges.Kahler.ShrinkerRigidity
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [T3Space X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

example (hw : IsPositiveForm w)
    (he : hw.ricci = a • w) (x : X) (u v : TangentSpace (realEuclideanModel n) x) :
    ricciTensor (realMetricOfPositive w hw) x u v =
      a * (realMetricOfPositive w hw).inner x u v :=
  hw.ricciTensor_of_einstein he x u v

example [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - d)) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
      Finite (TrivialProductGroup Y d) ∧
      (∀ γ : TrivialProductGroup Y d, IsProductMetricIsometry b γ.val) ∧
      ∃ (ψ : X ≃ₜ Y × R(d)) (η : X ≃ₜ TrivialProductQuotient Y d),
        (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
        IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η ∧
        ∃ k : ℝ, (∀ y, F y = k) ∧ ∀ x, f x = (a / 2) * ‖(ψ x).2‖ ^ 2 + k :=
  hs.exists_rigid_product_with_potential hc

example [ConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ d : ℕ, d ≤ n ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(n - d) Y)
      (_ : IsManifold I(n - d) ω Y) (b : ↥(closedForms (n - d) Y))
      (F : C^∞⟮𝓘(ℝ, V(n - d)), Y; ℝ⟯) (σ : Fin n ≃ Fin d ⊕ Fin (n - d))
      (φ : X ≃ₜ V(d) × Y) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - d)) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
      Finite (TrivialProductGroup Y d) ∧
      (∀ γ : TrivialProductGroup Y d, IsProductMetricIsometry b γ.val) ∧
      ∃ (ψ : X ≃ₜ Y × R(d)) (η : X ≃ₜ TrivialProductQuotient Y d),
        (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
        IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η :=
  hs.exists_rigid_product hc

assert_no_sorry IsPositiveForm.ricciTensor_of_einstein
assert_no_sorry IsKahlerRicciShrinker.exists_rigid_product_with_potential
assert_no_sorry IsKahlerRicciShrinker.exists_rigid_product
