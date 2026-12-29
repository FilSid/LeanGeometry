import LeanGeometry.Geometry.Kahler.ShrinkerFirstChern
import LeanGeometry.Topology.ConnectedCover
import LeanGeometry.Bridges.Kahler.ShrinkerRigidity

open KAWA LeanGeometry.Kahler Topology
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold

attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
local notation "R(" n ")" => EuclideanSpace ℝ (Fin (2 * n))

section Metric
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
  [ChartedSpace V(n) X] [IsManifold I(n) ω X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

example (s : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w s.positive) x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k))
      (φ : X ≃ₜ V(k) × N) (ψ : X ≃ₜ N × R(k)) (q : X ≃ₜ TrivialProductQuotient N k),
      IsHolomorphicProduct w b σ φ ∧
      firstChernClass b hb = (a / (2 * Real.pi)) • classOf (n - k) N b ∧
      firstChernClass b hb ∈ kahlerCone (n - k) N ∧
      hb.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - k)) y),
        ricciTensor (realMetricOfPositive b hb) y u v = a * (realMetricOfPositive b hb).inner y u v) ∧
      Finite (TrivialProductGroup N k) ∧
      (∀ g : TrivialProductGroup N k, IsProductMetricIsometry b g.val) ∧
      IsRealProduct w b ψ ∧ (∀ x, (ψ x).1 = (φ x).2) ∧
      (∀ x, q x = Quotient.mk'' (ψ x)) ∧ IsTrivialQuotientIsometry w b q ∧
      ∃ C : ℝ, ∀ x, f x = a / 2 * ‖(ψ x).2‖ ^ 2 + C := by
  obtain ⟨k,hk,N,t,t3,hcpt,hconn,chart,hman,b,F,σ,φ,hb,hm,he,hr,_,hfin,hi,ψ,q,hy,hq,hrp,hqi,
    C,_,hpot⟩ := s.exists_rigid_product_with_potential hc
  exact ⟨k,hk,N,t,t3,hcpt,hconn,chart,hman,b,hb.positive,σ,φ,ψ,q,hm,
    hb.firstChernClass_eq_smul,hb.firstChernClass_mem_kahlerCone,he,hr,hfin,hi,hrp,hy,hq,hqi,C,hpot⟩

example (s : IsKahlerRicciShrinker w f a) (hc : ∀ x, s.positive.scalar x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (hb : IsPositiveForm b) (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N),
      IsHolomorphicProduct w b σ φ ∧ c = a * (n - k : ℕ) ∧
      (∀ (g : Chart (n - k) N) z, z ∈ g.val.target →
        ∀ v, v ≠ 0 → 0 < hb.ricci.val g z ![v,Complex.I • v]) ∧
      ∃ C : ℝ, ∀ x, f x = a / 2 * ∑ i, ‖(φ x).1 i‖ ^ 2 + C := by
  obtain ⟨k,hk,N,t,t3,hcpt,hconn,chart,hman,b,F,σ,φ,hb,hm,_,_,_,ht,he,⟨C,hC⟩,hpot⟩ :=
    s.exists_kahler_einstein_product hc
  refine ⟨k,hk,N,t,t3,hcpt,hconn,chart,hman,b,hb.positive,σ,φ,hm,ht,?_,C,?_⟩
  · rw [he]
    exact hb.positive.smul s.scale_pos
  · intro x
    rw [hpot,hC]
end Metric

example {X Y G : Type*} [Group G] [Finite G] [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [IsCancelSMul G Y]
    {p : Y → X} (hp : IsQuotientMap p)
    (horb : ∀ {u v}, p u = p v ↔ u ∈ MulAction.orbit G v) :
    IsHomeomorph p ∧ Subsingleton G := by
  have h := hp.isQuotientCoveringMap_of_finite horb
  exact ⟨h.isCoveringMap.isHomeomorph_of_simplyConnectedSpace,h.subsingleton_of_simplyConnectedSpace⟩

#print axioms KAWA.firstChernClass_eq_smul_of_ricciForm_add_ddC
#print axioms KAWA.firstChernClass_mem_kahlerCone_of_ricciForm_add_ddC
#print axioms IsKahlerRicciShrinker.firstChernClass_eq_smul
#print axioms IsKahlerRicciShrinker.firstChernClass_mem_kahlerCone
#print axioms IsCoveringMap.isHomeomorph_of_simplyConnectedSpace
#print axioms IsQuotientCoveringMap.subsingleton_of_simplyConnectedSpace
#print axioms Topology.IsQuotientMap.isQuotientCoveringMap_of_properSMul
#print axioms Topology.IsQuotientMap.isQuotientCoveringMap_of_finite
#print axioms MulAction.subsingleton_of_simplyConnectedSpace_quotient
#print axioms IsKahlerRicciShrinker.exists_kahler_einstein_product
#print axioms IsPositiveForm.ricciTensor_of_einstein
#print axioms IsKahlerRicciShrinker.exists_rigid_product_with_potential
#print axioms IsKahlerRicciShrinker.exists_rigid_product
