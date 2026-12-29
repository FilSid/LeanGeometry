module

import LeanGeometry.Bridges.Kahler.EquivariantVolumePrimitive
import Mathlib.Util.AssertNoSorry

/-! # The moment and complex Hessian of the actual finite flow primitive -/

open LeanGeometry.Kahler KAWA Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hreg : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source →
      let P := fun s ↦ q.val ∘ Φ s ∘ e.val.symm
      ContDiffAt ℂ 2 (P t) z ∧ ContDiffAt ℝ 2 (Function.uncurry P) (t,z))
    (a b s : ℝ) :
    let ε := Real.exp (-2 * a * s)
    ∃ (U Fₛ : FunR),
      (∀ x, U x = 2 * ε * (∫ t in 0..s, f (Φ t x) + b)) ∧
      (∀ x, Fₛ x = ε * (f (Φ s x) + b)) ∧
      ∀ (e : Chart n X) z, z ∈ e.val.target →
        let Q := hw.chartGradient f e z
        (∀ u v, (ε • w + ddC n X U).val e z ![u,v] =
          ε * pullbackPairing w (Φ s) e z u v) ∧
        (∀ v, fderiv ℝ (Fₛ ∘ e.val.symm) z v =
          (ε • w + ddC n X U).val e z ![Q,Complex.I • v]) ∧
        (∀ v, fderiv ℝ (U ∘ e.val.symm) z v = 2 * ε *
          (∫ t in 0..s, fderiv ℝ (fun y ↦ f (Φ t (e.val.symm y)) + b) z v)) ∧
        fderiv ℝ (U ∘ e.val.symm) z Q = 2 * (Fₛ (e.val.symm z) - ε * (f (e.val.symm z) + b)) :=
  hw.exists_equivariant_primitive f Φ hγ hreg a b s

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_equivariant_primitive
