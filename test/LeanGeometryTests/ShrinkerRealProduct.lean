module

import LeanGeometry.Geometry.Kahler.RealProduct
import LeanGeometry.Geometry.Kahler.CompactFactor
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Function
open scoped Manifold ContDiff

local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

-- The regular fiber and the product determine the same compact Einstein
-- factor, with the original scale and twice the flat complex dimension.
example {n k m : ℕ} {F N X : Type*} [TopologicalSpace F] [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V(m) F] [ChartedSpace V(m) N] [ChartedSpace V(n) X]
    [IsManifold I(m) ω F] [IsManifold I(m) ω N] [IsManifold I(n) ω X]
    [CompactSpace F] [ConnectedSpace F] [PreconnectedSpace N] [T3Space N] [T3Space X]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}
    (h : IsHolomorphicProduct w b σ φ) (hs : IsKahlerRicciShrinker w f a)
    (hb : IsPositiveForm b) (hc : ∀ x, hs.positive.scalar x = c)
    (ι : F → X) (hp : MDifferentiable I(m) I(k) (fun x ↦ (φ (ι x)).1))
    (hq : ContMDiff I(m) I(m) ω (fun x ↦ (φ (ι x)).2))
    (hi : ∀ x, Injective (mfderiv I(m) (I(k).prod I(m)) (φ ∘ ι) x)) :
    CompactSpace N ∧ hb.ricci = a • b ∧ ∃ ψ : X ≃ₜ N × EuclideanSpace ℝ (Fin (2 * k)),
      (∀ x, (ψ x).1 = (φ x).2) ∧ IsRealProduct w b ψ := by
  have hN := (compact_factor_of_immersion hp hq hi).2
  exact ⟨hN, (h.einstein_factor hs hb hc).1, h.real_product⟩

assert_no_sorry LeanGeometry.Kahler.IsRealProduct
assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.real_product

example {n k m : ℕ} {N X : Type*} [TopologicalSpace N] [TopologicalSpace X]
    [ChartedSpace V(m) N] [ChartedSpace V(n) X]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) :
    ∃ ψ : X ≃ₜ N × EuclideanSpace ℝ (Fin (2 * k)), (∀ x, (ψ x).1 = (φ x).2) ∧
      (∀ x, ‖(ψ x).2‖ ^ 2 = ∑ i, ‖(φ x).1 i‖ ^ 2) ∧ IsRealProduct w b ψ :=
  h.real_product_norm

assert_no_sorry LeanGeometry.Kahler.IsHolomorphicProduct.real_product_norm
