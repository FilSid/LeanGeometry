module

import LeanGeometry.Geometry.Kahler.FlowPairing
import LeanGeometry.Bridges.Kahler.GradientFlow
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}
local notation "V" => (Fin n → ℂ)

example (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      0 ≤ hs.positive.ricci.val e z ![v, Complex.I • v]) :
    ∃ Φ : Flow ℝ X, ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ (u v : V) (t : ℝ),
      HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v)
        (2 * pullbackPairing (ddC n X f) (Φ t) e z u v) t ∧
      ∀ q : Chart n X, Φ t (e.val.symm z) ∈ q.val.source →
        let F := q.val ∘ Φ t ∘ e.val.symm
        pullbackPairing w (Φ t) e z u v = w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v] := by
  obtain ⟨Φ,_,hγ,hd⟩ := hs.exists_gradient_flow hR
  refine ⟨Φ,fun e z hz u v t ↦ ⟨hs.positive.hasDerivAt_pullbackPairing f Φ hγ hd e hz u v t,?_⟩⟩
  intro q hq
  exact pullbackPairing_apply w (Φ.continuous continuous_const continuous_id) e q hz hq
    ((hd t e q z hz hq).1.differentiableAt two_ne_zero) u v

assert_no_sorry LeanGeometry.Kahler.pullbackPairing
assert_no_sorry LeanGeometry.Kahler.pullbackPairing_apply
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_pullbackPairing
