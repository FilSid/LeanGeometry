module

import LeanGeometry.Geometry.Kahler.CartierFiber
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler

variable {R M : Type*} [CommRing R] [Algebra ℂ R]
    [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]

example (χ : R →ₐ[ℂ] ℂ) (s : M) (φ : Module.Dual R M) :
    (CartierFiber.eval M χ s).val φ = χ (φ s) := rfl

example (χ : R →ₐ[ℂ] ℂ) (v : CartierFiber M χ) :
    ∃ s : M, CartierFiber.eval M χ s = v :=
  CartierFiber.eval_surjective M χ v

example (χ : R →ₐ[ℂ] ℂ) (a : R) (s : M) :
    CartierFiber.eval M χ (a • s) = χ a • CartierFiber.eval M χ s :=
  CartierFiber.eval_smul χ a s

example {Y : Type*} [TopologicalSpace Y] (χ : Y → R →ₐ[ℂ] ℂ)
    (hc : ∀ a, Continuous (fun y ↦ χ y a)) (s : M) :
    IsClosed {y | CartierFiber.eval M (χ y) s = 0} :=
  CartierFiber.isClosed_zero χ hc s

variable [Module.Invertible R M]

example (χ : R →ₐ[ℂ] ℂ) : ∃ s : M, CartierFiber.eval M χ s ≠ 0 :=
  CartierFiber.exists_ne_zero M χ

example (χ : R →ₐ[ℂ] ℂ) (T : M →ₗ[ℂ] ℂ)
    (hT : ∀ a : R, ∀ s, T (a • s) = χ a • T s) (hn : T ≠ 0) :
    ∃ L : CartierFiber M χ →ₗ[ℂ] ℂ, (∀ s, L (CartierFiber.eval M χ s) = T s) ∧
      Function.Injective L := by
  obtain ⟨L, hL, hi⟩ := CartierFiber.exists_lift χ T hT
  exact ⟨L, hL, hi hn⟩

assert_no_sorry LeanGeometry.Kahler.cartierCoordinates
assert_no_sorry LeanGeometry.Kahler.CartierFiber
assert_no_sorry LeanGeometry.Kahler.CartierFiber.eval
assert_no_sorry LeanGeometry.Kahler.CartierFiber.eval_surjective
assert_no_sorry LeanGeometry.Kahler.CartierFiber.eval_smul
assert_no_sorry LeanGeometry.Kahler.CartierFiber.isClosed_zero
assert_no_sorry LeanGeometry.Kahler.CartierFiber.exists_ne_zero
assert_no_sorry LeanGeometry.Kahler.CartierFiber.exists_lift
