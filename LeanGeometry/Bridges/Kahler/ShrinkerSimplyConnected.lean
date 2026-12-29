module

public import LeanGeometry.Bridges.Kahler.ShrinkerCoverObstruction
import LeanGeometry.Bridges.Kahler.DiracCyclic
import LeanGeometry.Bridges.Kahler.DiracDenseRange
import LeanGeometry.Bridges.Kahler.DiracRellichCompact

/-! # Simple connectivity from the compact covering obstruction

The weighted Dirac operator on a compact shrinker rules out a free cyclic
action preserving the metric, complex structure and potential. Apply this
to the compact zero fiber on a simply connected covering.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA PolySection
open scoped ContDiff Manifold

universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace V(n) X] [IsManifold I(n) ω X] [ConnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

/-- On a compact Kähler shrinker a nontrivial finite cyclic action by
holomorphic isometries preserving the potential cannot be free. -/
theorem not_free_of_compact [T2Space X] [CompactSpace X] (hs : IsKahlerRicciShrinker w f a)
    {E : X ≃ₜ X} (hp : 1 < orderOf E)
    (hE : ContMDiff I(n) I(n) ω E) (hEi : ContMDiff I(n) I(n) ω E.symm)
    (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u, v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) := by
  intro hfree
  exact false_of_free_action hs.positive f hp hfree hE hEi hf hi
    (denseRange_gradeDirac hs) (totallyBounded_gradeDirac_unit_graph_ball hs 0)
    (exists_even_coercivity hs)

/-- A complete connected Kähler shrinker with nonnegative Ricci curvature
is simply connected. -/
theorem simplyConnectedSpace [T3Space X] (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) : SimplyConnectedSpace X := by
  by_contra hns
  obtain ⟨m, -, Y, t, h3, hc, hy, C, hm, b, F, hb, E, -, hp, hfree, hf, hE, hi⟩ :=
    hs.exists_free_compact_action_of_not_simplyConnected hR hns
  have h₁ := hE 1
  rw [pow_one] at h₁
  exact hb.not_free_of_compact hp.one_lt h₁.1 h₁.2 (by simpa only [pow_one] using hf 1)
    (by simpa only [pow_one] using hi 1) hfree

end LeanGeometry.Kahler.IsKahlerRicciShrinker
