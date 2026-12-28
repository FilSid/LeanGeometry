module

import LeanGeometry.Geometry.Kahler.MatrixEvolution
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set Complex
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f : FunR) (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (t : ℝ) :
    HasDerivAt (rescaledMetricMatrix w Φ a e z)
      ((2 : ℝ) • rescaledMetricMatrix (ddC n X f) Φ a e z t -
        (2 * a) • rescaledMetricMatrix w Φ a e z t) t := by
  exact hw.hasDerivAt_rescaledMetricMatrix f Φ hγ hreg a e hz t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_rescaledMetricMatrix
