module

import LeanGeometry.Bridges.Kahler.ShrinkerLimit
import Mathlib.Util.AssertNoSorry

/-! The same flow supplies homogeneity, local uniform convergence and
one local Lipschitz bound for all positive times. -/

open LeanGeometry.Kahler
open KAWA Set Real Filter Metric Topology
open scoped Manifold ContDiff NNReal

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ (b : ℝ) (Φ : Flow ℝ X) (G : X → ℝ),
      let F (t : ℝ) (x : X) := exp (-2 * a * t) * (f (Φ t x) + b)
      (∀ x, hs.positive.IsGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      (∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target → Φ t (e.val.symm z) ∈ q.val.source →
        let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
        ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z)) ∧
      Continuous G ∧ TendstoLocallyUniformly F G atTop ∧
      (∀ x, Antitone (fun t ↦ F t x)) ∧
      (∀ x, 0 ≤ G x ∧ ∀ t, G x ≤ F t x) ∧
      (∀ t x, G (Φ t x) = exp (2 * a * t) * G x) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ ball z r ⊆ e.val.target ∧
          LipschitzOnWith K (G ∘ e.val.symm) (ball z r) ∧
          ∀ t : ℝ, 0 ≤ t → LipschitzOnWith K (F t ∘ e.val.symm) (ball z r) := by
  obtain ⟨b,Φ,G,hγ,hreg,hG,hlim,hanti,hlo,hscale,hlip,_⟩ := hs.exists_rescaled_limit hR
  exact ⟨b,Φ,G,hγ,hreg,hG,hlim,hanti,hlo,hscale,hlip⟩

assert_no_sorry LeanGeometry.Kahler.IsKahlerRicciShrinker.exists_rescaled_limit
