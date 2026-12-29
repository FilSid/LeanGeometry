module

import LeanGeometry.Bridges.Kahler.ShrinkerRigidity
import LeanGeometry.Bridges.Kahler.ConstantScalarFlow
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "E(" k ")" => EuclideanSpace ℝ (Fin (2 * k))
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
  [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a c : ℝ}

example (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = c) :
    ∃ (C : ℝ) (Φ : Flow ℝ X),
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) Set.univ) ∧
      (∀ x, hs.positive.gradientSq f x = 2 * a * f x - C) ∧
      (∀ t x, f (Φ t x) = C / (2 * a) + Real.exp (2 * a * t) * (f x - C / (2 * a))) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ u v : V(n),
        (∀ t, a * pullbackPairing w (Φ t) e z u v =
          hs.positive.ricci.val e z ![u,v] +
          Real.exp (2 * a * t) * (ddC n X f).val e z ![u,v]) ∧
        Tendsto (fun t ↦ a * pullbackPairing w (Φ t) e z u v) atBot
          (𝓝 (hs.positive.ricci.val e z ![u,v])) ∧
        0 ≤ hs.positive.ricci.val e z ![u,Complex.I • u] := by
  obtain ⟨C, Φ, hC, _, hflow, _, _, hformula, h⟩ := hs.exists_gradient_flow_of_constant_scalar hc
  refine ⟨C, Φ, hflow, hC, hformula, fun e z hz u v ↦ ?_⟩
  exact ⟨(h e z hz u v).2.1, (h e z hz u v).2.2,
    hs.ricci_nonneg_of_constant_scalar_via_flow hc e hz u⟩

example (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, metricScalarAt (realMetricOfPositive w hs.positive) x = c) :
    ∃ k : ℕ, k ≤ n ∧ ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n - k) N)
      (_ : IsManifold I(n - k) ω N) (b : ↥(closedForms (n - k) N))
      (F : C^∞⟮𝓘(ℝ, V(n - k)), N; ℝ⟯) (hb : IsKahlerRicciShrinker b F a)
      (σ : Fin n ≃ Fin k ⊕ Fin (n - k)) (φ : X ≃ₜ V(k) × N)
      (Γ : Subgroup (Homeomorph (N × E(k)) (N × E(k))))
      (q : MulAction.orbitRel.Quotient Γ (N × E(k)) ≃ₜ N × E(k))
      (η : X ≃ₜ MulAction.orbitRel.Quotient Γ (N × E(k))) (d : ℝ),
      IsHolomorphicProduct w b σ φ ∧ hb.positive.ricci = a • b ∧
      (∀ y (u v : TangentSpace (realEuclideanModel (n - k)) y),
        ricciTensor (realMetricOfPositive b hb.positive) y u v =
          a * (realMetricOfPositive b hb.positive).inner y u v) ∧
      Finite Γ ∧ (∀ γ : Γ, IsProductMetricIsometry b γ.val) ∧
      (∀ γ : Γ, ∀ p : N × E(k), γ • p = p) ∧
      (∀ p : N × E(k), q.symm p = Quotient.mk'' p) ∧
      IsRealProduct w b (η.trans q) ∧
      (∀ x, (q (η x)).1 = (φ x).2) ∧
      (∀ y, F y = d) ∧ (∀ x, f x = (a / 2) * ‖(q (η x)).2‖ ^ 2 + d) := by
  obtain ⟨k, hk, N, t, T, hm, hconn, C, hN, b, F, σ, φ, hb, hφ, he, hr, _, hfin,
    hact, ψ, η, hsame, hproj, _, hq, d, hd, hf⟩ := hs.exists_rigid_product_with_potential hc
  let q := trivialProductQuotientHomeomorph (N := N) (k := k)
  have heq (x : X) : q (η x) = ψ x := by
    rw [hproj]
    exact q.apply_symm_apply _
  refine ⟨k, hk, N, t, T, hm, hconn, C, hN, b, F, hb, σ, φ, TrivialProductGroup N k,
    q, η, d, hφ, he, hr, hfin, hact, trivialProductGroup_smul,
    trivialProductQuotientHomeomorph_symm_apply, hq, ?_, hd, ?_⟩
  · intro x
    rw [heq, hsame]
  · intro x
    rw [heq, hf]

example (N : Type u) [TopologicalSpace N] :
    Finite (TrivialProductGroup N 0) ∧
    ∀ p : N × E(0), trivialProductQuotientHomeomorph.symm p = Quotient.mk'' p :=
  ⟨trivialProductGroup_finite, trivialProductQuotientHomeomorph_symm_apply⟩

assert_no_sorry IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
assert_no_sorry IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow
assert_no_sorry IsKahlerRicciShrinker.exists_rigid_product
assert_no_sorry IsKahlerRicciShrinker.exists_rigid_product_with_potential
#print axioms IsKahlerRicciShrinker.exists_gradient_flow_of_constant_scalar
#print axioms IsKahlerRicciShrinker.ricci_nonneg_of_constant_scalar_via_flow
#print axioms IsKahlerRicciShrinker.exists_product_via_regular_fibers
#print axioms IsHolomorphicProduct.einstein_factor
#print axioms IsKahlerRicciShrinker.exists_rigid_product_with_potential
#print axioms IsKahlerRicciShrinker.exists_rigid_product
