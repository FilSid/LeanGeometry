module

import LeanGeometry.Bridges.Kahler.ShrinkerRealScalar
import LeanGeometry.Bridges.Kahler.ShrinkerRealSoliton
import LeanGeometry.Geometry.Kahler.RealProductQuotient
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff RealInnerProductSpace

attribute [local instance] realEuclideanModel_manifold

local notation "V(" n ")" => (Fin n → ℂ)
local notation "R(" k ")" => EuclideanSpace ℝ (Fin (2 * k))

namespace RigidityReview

-- This client starts at the output of Theorem 1.2. It does not obtain the splitting.
theorem same_factor {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N]
    [IsManifold 𝓘(ℂ, V(n)) ω X] [IsManifold 𝓘(ℂ, V(m)) ω N]
    [T3Space X] [T3Space N] [CompactSpace N] [PreconnectedSpace N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}
    (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c)
    (hb : IsPositiveForm b) {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (h : IsHolomorphicProduct w b σ φ) :
    n = k + m ∧
    (∀ y (u v : TangentSpace (realEuclideanModel m) y),
      ricciTensor (realMetricOfPositive b hb) y u v =
        a * (realMetricOfPositive b hb).inner y u v) ∧
    (∀ z y y', f (φ.symm (z,y)) = f (φ.symm (z,y'))) ∧
    Finite (TrivialProductGroup N k) ∧
    (∀ γ : TrivialProductGroup N k, IsProductMetricIsometry b γ.val) ∧
    ∃ (ψ : X ≃ₜ N × R(k)) (η : X ≃ₜ TrivialProductQuotient N k),
      (∀ x, (ψ x).1 = (φ x).2) ∧ (∀ x, η x = Quotient.mk'' (ψ x)) ∧
      IsRealProduct w b ψ ∧ IsTrivialQuotientIsometry w b η := by
  have hc' (x : X) : hs.positive.scalar x = c / 2 := by
    have ht := hs.positive.metricScalarAt_eq_two_mul_scalar
      (realMetricOfPositive_inner w hs.positive) x
    rw [hc] at ht
    exact (eq_div_iff_mul_eq two_ne_zero).mpr ((mul_comm _ _).trans ht.symm)
  obtain ⟨he, hconst⟩ := h.einstein_factor hs hb hc'
  obtain ⟨ψ, hψ, hi⟩ := h.real_product
  obtain ⟨η, hη, hm⟩ := hi.trivial_quotient
  refine ⟨?_, ?_, ?_, trivialProductGroup_finite, fun γ ↦ trivialGroup_isometry γ,
    ψ, η, hψ, hη, hi, hm⟩
  · simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr σ
  · intro y u v
    rw [← ricciFun_eq_ricciTensor_of_basis_identity _ _ (chartRiemannBasisIdentity_LeviCivita _ _),
      hb.ricciFun_eq_realMetricAt (realMetricOfPositive_inner b hb), he,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, realMetricOfPositive_inner b hb,
      realMetricAt_apply, realMetricAt_apply]
    rfl
  · intro z y y'
    obtain ⟨d, hd⟩ := hconst z y
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hd
    exact (hd y (Set.mem_univ y)).trans (hd y' (Set.mem_univ y')).symm

assert_no_sorry same_factor
#print axioms same_factor
#print axioms LeanGeometry.Kahler.IsHolomorphicProduct.einstein_factor
#print axioms LeanGeometry.Kahler.IsPositiveForm.metricScalarAt_eq_two_mul_scalar
#print axioms LeanGeometry.Kahler.IsHolomorphicProduct.real_product
#print axioms LeanGeometry.Kahler.IsRealProduct.trivial_quotient
#print axioms LeanGeometry.Kahler.trivialGroup_isometry

end RigidityReview
