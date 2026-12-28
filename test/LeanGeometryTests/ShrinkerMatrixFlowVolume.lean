module

import LeanGeometry.Geometry.Kahler.MatrixFlowVolume
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix Set
open scoped ContDiff Manifold ComplexOrder Matrix.Norms.Elementwise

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
    let M := rescaledMetricMatrix w Φ a e z
    HasDerivAt (fun s ↦ (M s).det.re)
      (2 * (preferredTrace w (ddC n X f).val (Φ t (e.val.symm z)) - n * a) * (M t).det.re) t := by
  exact hw.hasDerivAt_rescaledMetricMatrix_det f Φ hγ hreg a e hz t

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_rescaledMetricMatrix_det
