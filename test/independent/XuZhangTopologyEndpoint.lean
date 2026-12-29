import LeanGeometry.Bridges.Kahler.ShrinkerSimplyConnected
import LeanGeometry.Bridges.Kahler.ShrinkerZeroProduct
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff
namespace TopologyEndpointReviewer
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [ConnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

theorem cyclic_witness [T2Space X] [CompactSpace X] (hs : IsKahlerRicciShrinker w f a)
    (E : X ≃ₜ X) (hp : Nat.Prime (orderOf E))
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ∃ (i : ℕ) (x : X), ¬ orderOf E ∣ i ∧ (E ^ i) x = x := by
  by_contra h
  exact hs.not_free_of_compact hp.one_lt hE hEi hf hi
    (fun i hneq x he ↦ h ⟨i,x,hneq,he⟩)

theorem product_and_positive_point [T3Space X] (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    SimplyConnectedSpace X ∧
    ∃ k ≤ n, ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n-k) N)
      (_ : IsManifold I(n-k) ω N) (b : ↥(closedForms (n-k) N))
      (F : C^∞⟮𝓘(ℝ, V(n-k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n-k))
      (φ : X ≃ₜ V(k) × N) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n-k) N) z, z ∈ g.val.target → ∀ v,
        0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      ((∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧ ∀ v, v ≠ 0 →
        0 < hs.positive.ricci.val e z ![v, Complex.I • v]) → k = 0 ∧ CompactSpace X) := by
  have hsc : SimplyConnectedSpace X := hs.simplyConnectedSpace hn
  obtain ⟨k, hk, N, t, h₃, hc, hconn, C, M, b, F, σ, φ, hb, hprod, hr⟩ :=
    hs.exists_product_of_simplyConnected hn
  refine ⟨hsc, k, hk, N, t, h₃, hc, hconn, C, M, b, F, σ, φ, hb, hprod, hr, fun hp ↦ ?_⟩
  refine ⟨?_, hprod.compactSpace_of_ricci_pos hs.positive hb.positive hp⟩
  obtain ⟨e, _, hz, hv⟩ := hp
  exact hprod.eq_zero_of_ricci_pos hs.positive hb.positive e hz hv

assert_no_sorry IsKahlerRicciShrinker.not_free_of_compact
assert_no_sorry IsKahlerRicciShrinker.simplyConnectedSpace
assert_no_sorry product_and_positive_point
assert_no_sorry cyclic_witness
#print axioms IsKahlerRicciShrinker.not_free_of_compact
#print axioms IsKahlerRicciShrinker.simplyConnectedSpace
#print axioms product_and_positive_point
#print axioms cyclic_witness
end TopologyEndpointReviewer
