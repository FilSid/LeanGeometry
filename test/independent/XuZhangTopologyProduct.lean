import LeanGeometry.Bridges.Kahler.ShrinkerSplitting
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA
open scoped Manifold ContDiff
namespace TopologyProductReviewer
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] [ConnectedSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

theorem product_same_witness (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ k ≤ n, ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T3Space N)
      (_ : CompactSpace N) (_ : ConnectedSpace N) (_ : ChartedSpace V(n-k) N)
      (_ : IsManifold I(n-k) ω N) (b : ↥(closedForms (n-k) N))
      (F : C^∞⟮𝓘(ℝ, V(n-k)), N; ℝ⟯) (σ : Fin n ≃ Fin k ⊕ Fin (n-k))
      (φ : X ≃ₜ V(k) × N) (hb : IsKahlerRicciShrinker b F a),
      IsHolomorphicProduct w b σ φ ∧
      (∀ (g : Chart (n-k) N) z, z ∈ g.val.target → ∀ v,
        0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      (∀ z : V(k), ∃ F' : C^∞⟮𝓘(ℝ, V(n-k)), N; ℝ⟯,
        (∀ y, F' y = f (φ.symm (z,y))) ∧ IsKahlerRicciShrinker b F' a) ∧
      ((∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧ ∀ v, v ≠ 0 →
        0 < hs.positive.ricci.val e z ![v, Complex.I • v]) → k = 0 ∧ CompactSpace X) := by
  obtain ⟨k, hk, N, t, h₃, hc, hconn, C, M, b, F, σ, φ, hb, hprod, hr⟩ :=
    hs.exists_product_via_global_projection hn
  refine ⟨k, hk, N, t, h₃, hc, hconn, C, M, b, F, σ, φ, hb, hprod, hr,
    fun z ↦ hprod.shrinker_slice hs hb.positive z, fun hp ↦ ?_⟩
  refine ⟨?_, hprod.compactSpace_of_ricci_pos hs.positive hb.positive hp⟩
  obtain ⟨e, _, hz, hv⟩ := hp
  exact hprod.eq_zero_of_ricci_pos hs.positive hb.positive e hz hv

theorem compact_of_positive_at_one_point (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (p : X)
    (hp : ∀ v : V(n), v ≠ 0 →
      0 < hs.positive.ricci.val (achart V(n) p) (chartAt V(n) p p) ![v, Complex.I • v]) :
    CompactSpace X :=
  hs.compactSpace_via_product hn
    ⟨achart V(n) p, _, (chartAt V(n) p).map_source (mem_chart_source _ _), hp⟩

assert_no_sorry IsKahlerRicciShrinker.exists_product_via_global_projection
assert_no_sorry IsKahlerRicciShrinker.compactSpace_via_product
assert_no_sorry product_same_witness
assert_no_sorry compact_of_positive_at_one_point
#print axioms IsKahlerRicciShrinker.exists_product_via_global_projection
#print axioms IsKahlerRicciShrinker.compactSpace_via_product
#print axioms product_same_witness
#print axioms compact_of_positive_at_one_point
end TopologyProductReviewer
