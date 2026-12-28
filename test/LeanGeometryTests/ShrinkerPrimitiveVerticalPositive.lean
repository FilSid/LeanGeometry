module

import LeanGeometry.Geometry.Kahler.PrimitiveVerticalPositive
import Mathlib.Util.AssertNoSorry

/-! # Strict positivity of the vertical weight in a holomorphic submersion -/

open LeanGeometry.Kahler
open KAWA Matrix
open scoped ComplexOrder Manifold ContDiff

variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    (A : ↥(closedForms n X)) (hA : IsPositiveForm A) :
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    Continuous (horizontalMixedDensity w Q A T) ∧
      ∀ x, 0 < horizontalMixedDensity w Q A T x :=
  IsPositiveForm.vertical_density_pos hw σ T hT u hu hs A hA

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.vertical_density_pos
