module

import LeanGeometry.Geometry.Kahler.PrimitiveDominance
import Mathlib.Util.AssertNoSorry

/-! # Positivity of the trace residual from a horizontal matrix inequality -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hs : Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {A : ↥(closedForms n X)} (hA : IsPositiveForm A)
    {β : Matrix (Fin d) (Fin d) ℂ} (hβ : β.PosSemidef)
    (hdom : let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      (metricMatrix A e z - Rᴴ * β * R).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let x := e.val.symm z
    0 ≤ (ε ^ r)⁻¹ * horizontalMixedDensity w Q A S x -
      (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x * β.trace.re :=
  IsPositiveForm.horizontal_trace_nonneg_of_dominance hw σ hd S T hS hT u hu e hz hs hA hβ hdom hε

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.horizontal_trace_nonneg_of_dominance
