module

import LeanGeometry.Geometry.Kahler.PrimitiveHessian
import Mathlib.Util.AssertNoSorry

/-! The scaled pullback formula on an arbitrary pair of vectors. -/

open LeanGeometry.Kahler KAWA Set Real
open scoped ContDiff Manifold

variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let F := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (F t) z ∧ ContDiffAt ℝ 2 (Function.uncurry F) (t,z))
    (a b s : ℝ) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    let U := fun x ↦ 2 * exp (-2 * a * s) * (∫ t in 0..s, f (Φ t x) + b)
    ContDiffAt ℝ 2 (U ∘ e.val.symm) z ∧ ∀ u v,
      exp (-2 * a * s) * pullbackPairing w (Φ s) e z u v =
        exp (-2 * a * s) * w.val e z ![u,v] + localDDC (U ∘ e.val.symm) z ![u,v] :=
  hw.rescaled_pullback_eq f Φ hγ hreg a b s e hz

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.rescaled_pullback_eq
