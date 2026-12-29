import LeanGeometry.Bridges.Kahler.DiracDenseRange
import LeanGeometry.Bridges.Kahler.DiracRellichCompact
import LeanGeometry.Bridges.Kahler.DiracCyclic
import Mathlib.Util.AssertNoSorry

open LeanGeometry LeanGeometry.Kahler LeanGeometry.Kahler.PolySection KAWA
open scoped Manifold ContDiff
namespace TopologyAnalyticReviewer
universe u
local notation "V(" n ")" => (Fin n → ℂ)
local notation "I(" n ")" => 𝓘(ℂ, V(n))
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace V(n) X]
    [IsManifold I(n) ω X] [T2Space X] [CompactSpace X] {w : ↥(closedForms n X)}
    {f : C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯} {a : ℝ}

theorem analytic_inputs (hs : IsKahlerRicciShrinker w f a) :
    DenseRange (gradeDirac hs.positive f 0) ∧
    (∀ j : ℕ, TotallyBounded {v : ↥(grade hs.positive f j) | ‖v‖ ≤ 1 ∧
      ‖gradeDirac hs.positive f j v‖ ≤ 1}) ∧
    (∀ u, ‖u‖ ≤ (Real.sqrt a)⁻¹ * ‖gradeDirac hs.positive f 1 u‖) :=
  ⟨denseRange_gradeDirac hs, totallyBounded_gradeDirac_unit_graph_ball hs, odd_coercivity hs⟩

theorem cyclic_test [ConnectedSpace X] (hs : IsKahlerRicciShrinker w f a)
    (E : X ≃ₜ X) (ho : 1 < orderOf E)
    (hm : ContMDiff I(n) I(n) ω E) (hi : ContMDiff I(n) I(n) ω E.symm)
    (hp : ∀ x, f (E x) = f x)
    (he : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (H z) ![fderiv ℂ H z u, fderiv ℂ H z v]) :
    ¬ (∀ i : ℕ, ¬ orderOf E ∣ i → ∀ x, (E ^ i) x ≠ x) := fun hfree ↦
  false_of_free_action hs.positive f ho hfree hm hi hp he (analytic_inputs hs).1
    ((analytic_inputs hs).2.1 0) (exists_even_coercivity hs)

assert_no_sorry denseRange_gradeDirac
assert_no_sorry totallyBounded_gradeDirac_unit_graph_ball
assert_no_sorry totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le
assert_no_sorry analytic_inputs
assert_no_sorry cyclic_test
#print axioms denseRange_gradeDirac
#print axioms totallyBounded_gradeDirac_unit_graph_ball
#print axioms totallyBounded_gradeDirac_unit_graph_ball_of_barPair_le
#print axioms analytic_inputs
#print axioms cyclic_test
end TopologyAnalyticReviewer
