module

import LeanGeometry.Geometry.Kahler.HorizontalBackwardInvariant
import Mathlib.Util.AssertNoSorry

/-! The rescaled limit and the original gradient flow respect the same symmetry. -/

open LeanGeometry.Kahler
open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example [T2Space X]
    (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} {G : X → ℝ} (hlim : TendstoLocallyUniformly
      (fun t x ↦ Real.exp (-2 * a * t) * (f (Φ t x) + b)) G atTop)
    (D : X ≃ₜ X) (hf : ∀ x, f (D x) = f x)
    (hD : ∀ (e q : Chart n X) z, z ∈ e.val.target → D (e.val.symm z) ∈ q.val.source →
      let F := q.val ∘ D ∘ e.val.symm
      ContDiffAt ℂ ω F z ∧ ∀ u v, w.val e z ![u,v] =
        w.val q (F z) ![fderiv ℂ F z u, fderiv ℂ F z v]) :
    (∀ t x, Φ t (D x) = D (Φ t x)) ∧ ∀ x, G (D x) = G x :=
  hw.rescaled_limit_eq_of_isometry f Φ hγ hlim D hf hD

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rescaled_limit_eq_of_isometry
