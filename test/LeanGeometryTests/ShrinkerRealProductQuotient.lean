module

import LeanGeometry.Geometry.Kahler.RealProductQuotient
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped Manifold ContDiff RealInnerProductSpace
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))

-- One and the same quotient, factor, projection and metric identity for any k and N.
example {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {ψ : X ≃ₜ N × R(k)} (h : IsRealProduct w b ψ) :
    Finite (TrivialProductGroup N k) ∧
    (∀ γ : TrivialProductGroup N k, IsProductMetricIsometry b γ.val) ∧
    ∃ η : X ≃ₜ TrivialProductQuotient N k,
      (∀ x, η x = Quotient.mk'' (ψ x)) ∧
      ∀ (e : Chart n X) (g : Chart m N) z, z ∈ e.val.target →
        ((trivialProductQuotientHomeomorph (N := N) (k := k)) (η (e.val.symm z))).1 ∈
          g.val.source →
        let q := fun x ↦ g.val ((trivialProductQuotientHomeomorph (N := N) (k := k))
          (η (e.val.symm x))).1
        let p := fun x ↦ ((trivialProductQuotientHomeomorph (N := N) (k := k))
          (η (e.val.symm x))).2
        ContDiffAt ℝ ∞ q z ∧ ContDiffAt ℝ ∞ p z ∧
          ∀ u v : V(n), w.val e z ![u,Complex.I • v] =
            b.val g (q z) ![fderiv ℝ q z u,Complex.I • fderiv ℝ q z v] +
              ⟪fderiv ℝ p z u,fderiv ℝ p z v⟫ := by
  refine ⟨trivialProductGroup_finite, fun γ ↦ trivialGroup_isometry γ, ?_⟩
  obtain ⟨η, hη, hmetric⟩ := h.trivial_quotient
  exact ⟨η, hη, hmetric⟩

-- The Einstein factor and quotient isometry use the same form b.
example {n m k : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N]
    [IsManifold I(n) ω X] [IsManifold I(m) ω N]
    [T3Space X] [T3Space N] [CompactSpace N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}
    (h : IsHolomorphicProduct w b σ φ) (hs : IsKahlerRicciShrinker w f a)
    (hb : IsPositiveForm b) (hc : ∀ x, hs.positive.scalar x = c) :
    hb.ricci = a • b ∧
    ∃ η : X ≃ₜ TrivialProductQuotient N k, IsTrivialQuotientIsometry w b η := by
  obtain ⟨ψ, _, hψ⟩ := h.real_product
  obtain ⟨η, _, hη⟩ := hψ.trivial_quotient
  exact ⟨(h.einstein_factor hs hb hc).1, η, hη⟩

-- The flat factor can have real dimension zero, for an arbitrary N.
example {n m : ℕ} {X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
    [ChartedSpace V(n) X] [ChartedSpace V(m) N]
    {w : ↥(closedForms n X)} {b : ↥(closedForms m N)}
    {ψ : X ≃ₜ N × R(0)} (h : IsRealProduct w b ψ) :
    ∃ η : X ≃ₜ TrivialProductQuotient N 0,
      (∀ x, η x = Quotient.mk'' (ψ x)) ∧ IsTrivialQuotientIsometry w b η :=
  h.trivial_quotient

assert_no_sorry LeanGeometry.Kahler.TrivialProductGroup
assert_no_sorry LeanGeometry.Kahler.TrivialProductQuotient
assert_no_sorry LeanGeometry.Kahler.trivialProductQuotientHomeomorph
assert_no_sorry LeanGeometry.Kahler.trivialProductQuotientHomeomorph_symm_apply
assert_no_sorry LeanGeometry.Kahler.IsProductMetricIsometry
assert_no_sorry LeanGeometry.Kahler.trivialGroup_isometry
assert_no_sorry LeanGeometry.Kahler.IsTrivialQuotientIsometry
assert_no_sorry LeanGeometry.Kahler.IsRealProduct.trivial_quotient
assert_no_sorry LeanGeometry.Kahler.trivialProductGroup_finite
assert_no_sorry LeanGeometry.Kahler.trivialProductGroup_smul
