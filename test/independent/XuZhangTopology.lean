import LeanGeometry.Bridges.Kahler.ShrinkerZeroProduct
import LeanGeometry.Bridges.Kahler.ShrinkerCoverObstruction
import LeanGeometry.Topology.ShrinkerCoverTopology
import LeanGeometry.Bridges.Kahler.ShrinkerCover
import LeanGeometry.Bridges.Kahler.ShrinkerProper
import LeanGeometry.Geometry.Kahler.GradientMonotonicity
import LeanGeometry.Bridges.Kahler.DiracCyclic
import LeanGeometry.Bridges.Kahler.DiracCoercivity
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler LeanGeometry.Kahler.PolySection KAWA
open scoped Manifold ContDiff

namespace TopologyReviewer

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T3Space X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

theorem positive_point_test [SimplyConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v])
    (hp : ∃ (e : Chart n X) (z : V(n)), z ∈ e.val.target ∧ ∀ v, v ≠ 0 →
      0 < hs.positive.ricci.val e z ![v, Complex.I • v]) : CompactSpace X := by
  obtain ⟨d, _, Y, _, _, _, _, _, _, b, F, σ, φ, hb, hprod, _⟩ :=
    hs.exists_product_of_simplyConnected hn
  exact hprod.compactSpace_of_ricci_pos hs.positive hb.positive hp

theorem central_fiber_test [SimplyConnectedSpace X]
    (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ d ≤ n, ∃ Z : X → V(d),
      CompactSpace {x // Z x = 0} ∧ ConnectedSpace {x // Z x = 0} ∧
      ∃ (_ : ChartedSpace V(n-d) {x // Z x = 0})
        (_ : IsManifold I(n-d) ω {x // Z x = 0})
        (b : ↥(closedForms (n-d) {x // Z x = 0}))
        (F : C^∞⟮𝓘(ℝ, V(n-d)), {x // Z x = 0}; ℝ⟯)
        (σ : Fin n ≃ Fin d ⊕ Fin (n-d)) (φ : X ≃ₜ V(d) × {x // Z x = 0})
        (hb : IsKahlerRicciShrinker b F a),
        (∀ (g : Chart (n-d) {x // Z x = 0}) z, z ∈ g.val.target → ∀ v,
          0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
        (∀ t, F t = f t.val) ∧ (∀ x, (φ x).1 = Z x) ∧ IsHolomorphicProduct w b σ φ := by
  obtain ⟨_, _, _, d, Z, hd, _, _, _, hK, hc, C, M, b, F, σ, φ, hb,
    hF, hR, hprod, hfirst, _⟩ := hs.exists_zero_fiber_product hn
  exact ⟨d, hd, Z, hK, hc, C, M, b, F, σ, φ, hb, hR, hF, hfirst, hprod⟩

theorem universal_cover_test [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y) (_ : SimplyConnectedSpace Y)
      (p : Y → X), IsCoveringMap p ∧ Function.Surjective p ∧ ∀ x, Finite (p ⁻¹' {x}) := by
  obtain ⟨Y, t, h₃, _, hsc, p, hp, hsurj⟩ := exists_simplyConnected_cover_of_chartedSpace V(n) X
  let := hp.isLocalHomeomorph.chartedSpaceComap (H := V(n))
  let := hp.isLocalHomeomorph.isManifold_chartedSpaceComap (I := I(n)) (n := ω)
  have h := hs.lift_cover hp
  have ht := h.positive.scalar_nonneg_of_ricci_nonneg (hs.ricci_nonneg_lift_cover hp hn)
  have hf : IsProperMap ((f : X → ℝ) ∘ p) := h.isProperMap ht
  exact ⟨Y, t, h₃, hsc, p, hp, hsurj, finite_fiber_of_isProperMap_comp hp hf⟩

theorem compact_obstruction_test [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (hn : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) (hns : ¬ SimplyConnectedSpace X) :
    ∃ m ≤ n, ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T3Space Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (_ : ChartedSpace V(m) Y)
      (_ : IsManifold I(m) ω Y) (b : ↥(closedForms m Y))
      (F : C^∞⟮𝓘(ℝ, V(m)), Y; ℝ⟯) (hb : IsKahlerRicciShrinker b F a) (E : Y ≃ₜ Y),
      (∀ (g : Chart m Y) z, z ∈ g.val.target → ∀ v,
        0 ≤ hb.positive.ricci.val g z ![v, Complex.I • v]) ∧
      Nat.Prime (orderOf E) ∧ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ y, (E ^ i) y ≠ y) ∧
      (∀ y, F (E y) = F y) ∧ ContMDiff I(m) I(m) ω E ∧ ContMDiff I(m) I(m) ω E.symm ∧
      ¬ (DenseRange (gradeDirac hb.positive F 0) ∧
        TotallyBounded {u : ↥(grade hb.positive F 0) | ‖u‖ ≤ 1 ∧ ‖gradeDirac hb.positive F 0 u‖ ≤ 1}) := by
  obtain ⟨m, hm, Y, t, h3, hK, hc, C, M, b, F, hb, E, hr, hd, hfree, hf, hh, hi⟩ :=
    hs.exists_free_compact_action_of_not_simplyConnected hn hns
  specialize hh 1
  specialize hf 1
  specialize hi 1
  rw [pow_one] at hh hf hi
  refine ⟨m, hm, Y, t, h3, hK, hc, C, M, b, F, hb, E, hr, hd, hfree, hf, hh.1, hh.2, ?_⟩
  rintro ⟨hD, hR⟩
  exact false_of_free_action hb.positive F hd.one_lt hfree hh.1 hh.2 hf hi hD hR
    (exists_even_coercivity hb)

assert_no_sorry IsKahlerRicciShrinker.exists_zero_fiber_product
assert_no_sorry IsKahlerRicciShrinker.exists_product_of_simplyConnected
assert_no_sorry IsKahlerRicciShrinker.exists_free_compact_action_of_not_simplyConnected
assert_no_sorry false_of_free_action
assert_no_sorry norm_sq_dirac
assert_no_sorry exists_even_coercivity
#print axioms central_fiber_test
#print axioms positive_point_test
#print axioms universal_cover_test
#print axioms compact_obstruction_test
#print axioms IsKahlerRicciShrinker.exists_free_compact_action_of_not_simplyConnected
#print axioms false_of_free_action
#print axioms norm_sq_dirac
#print axioms exists_even_coercivity
end TopologyReviewer
