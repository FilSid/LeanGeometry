import LeanGeometry.Bridges.Kahler.ShrinkerFanoRigidity

open KAWA LeanGeometry.Kahler DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold
attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
  [ChartedSpace V(n) X] [IsManifold I(n) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}
  (s : IsKahlerRicciShrinker w f a)

-- The original real scalar hypothesis suffices for the full quotient predicate.
example (hc : ∀ x, metricScalarAt (realMetricOfPositive w s.positive) x = c) :
    IsRigid (realMetricOfPositive w s.positive) := by
  apply s.isRigid_of_constant_scalar (c := c / 2)
  intro x
  rw [← hc x, s.positive.metricScalarAt_eq_two_mul_scalar
    (realMetricOfPositive_inner w s.positive) x, mul_div_cancel_left₀ _ two_ne_zero]

-- Both directions quantify over arbitrary complete shrinkers without further input.
example : IsRigid (realMetricOfPositive w s.positive) ↔
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ hb.ricci = a • b ∧
      firstChernClass b hb ∈ kahlerCone (n - k) N ∧
      ∃ C : ℝ, ∀ x, f x = a / 2 * ∑ i, ‖(φ x).1 i‖ ^ 2 + C :=
  s.isRigid_iff_exists_fano_kahler_einstein_product

-- No scalar, Ricci sign or topology hypothesis in the forward direction.
example (hr : IsRigid (realMetricOfPositive w s.positive)) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ IsPositiveForm hb.ricci ∧
      firstChernClass b hb ∈ kahlerCone (n - k) N ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - k)) y),
        ricciTensor (realMetricOfPositive b hb) y u v = a * (realMetricOfPositive b hb).inner y u v) ∧
      ∃ C : ℝ, ∀ z y, f (φ.symm (z,y)) = a / 2 * ∑ i, ‖z i‖ ^ 2 + C := by
  obtain ⟨k,hk,N,t,h3,hc,hy,charts,man,b,hb,σ,φ,hp,he,hF,C,hf⟩ :=
    s.isRigid_iff_exists_fano_kahler_einstein_product.mp hr
  refine ⟨k,hk,N,t,h3,hc,hy,charts,man,b,hb,σ,φ,hp,?_,hF,hb.ricciTensor_of_einstein he,C,?_⟩
  · rw [he]
    exact hb.smul s.scale_pos
  · intro z y
    rw [hf,φ.apply_symm_apply]

-- Conversely the product metric itself already gives a finite quotient.
example {k m : ℕ} {N : Type u} [TopologicalSpace N] [T3Space N] [ChartedSpace V(m) N]
    [IsManifold I(m) ω N] {b : ↥(closedForms m N)}
    {σ : Fin n ≃ Fin k ⊕ Fin m} {φ : X ≃ₜ V(k) × N}
    (hp : IsHolomorphicProduct w b σ φ) (hb : IsPositiveForm b)
    (he : hb.ricci = c • b) : IsRigid (realMetricOfPositive w s.positive) :=
  hp.isRigid_of_einstein s.positive hb he

-- Connected quotient coverings have both the trivial group and an inverse projection.
example (hr : IsRigid (realMetricOfPositive w s.positive))
    {Y G : Type*} [TopologicalSpace Y] [ConnectedSpace Y] [Group G]
    [MulAction G Y] {p : Y → X} (hq : IsQuotientCoveringMap p G) :
    SimplyConnectedSpace X ∧ Subsingleton G ∧ IsHomeomorph p := by
  let : SimplyConnectedSpace X := s.simplyConnectedSpace_of_isRigid hr
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace V(n) X
  exact ⟨inferInstance, s.subsingleton_of_isRigid_of_quotientCovering hr hq,
    hq.isCoveringMap.isHomeomorph_of_simplyConnectedSpace⟩

#print axioms IsHolomorphicProduct.isRigid_of_einstein
#print axioms IsKahlerRicciShrinker.isRigid_of_constant_scalar
#print axioms IsKahlerRicciShrinker.isRigid_iff_constant_scalar
#print axioms IsKahlerRicciShrinker.simplyConnectedSpace_of_isRigid
#print axioms IsKahlerRicciShrinker.subsingleton_of_isRigid_of_quotientCovering
#print axioms IsKahlerRicciShrinker.isRigid_iff_exists_fano_kahler_einstein_product
