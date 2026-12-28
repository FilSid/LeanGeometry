module

import LeanGeometry.Geometry.Kahler.PrimitiveDeterminant
import Mathlib.Util.AssertNoSorry

/-! # Bounding the full determinant error by the first trace mass -/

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
    (W : ↥(closedForms n X)) (hW : IsPositiveForm W) (C : ℝ) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (e : Chart n X) (z : V(n)), z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z) →
      ∀ A : ↥(closedForms n X), IsPositiveForm A →
      ∀ β : Matrix (Fin d) (Fin d) ℂ, β.PosSemidef →
      let R := LinearMap.toMatrix' (fderiv ℂ (u ∘ e.val.symm) z).toLinearMap
      let x := e.val.symm z
      (metricMatrix A e z - Rᴴ * β * R).PosSemidef →
      (metricMatrix W e z - metricMatrix A e z).PosSemidef →
      horizontalMixedDensity w Q W S x ≤ C * horizontalMixedDensity w Q W T x →
      ∀ ε : ℝ, 0 < ε →
      let V₀ := (ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x
      let m := (ε ^ r)⁻¹ * horizontalMixedDensity w Q A S x - V₀ * β.trace.re
      let a := (ε ^ r)⁻¹ * mixedDensity w (fun _ ↦ A) x - V₀ * β.det.re
      0 ≤ a ∧ a ≤ L * m :=
  IsPositiveForm.exists_det_error_le_trace hw σ hd S T hS hT u hu W hW C

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_det_error_le_trace
