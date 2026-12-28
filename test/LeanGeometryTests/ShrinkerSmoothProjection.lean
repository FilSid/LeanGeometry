module

import LeanGeometry.Geometry.Kahler.SmoothProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter
open scoped Manifold ContDiff Topology ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n

example (hw : IsPositiveForm w)
    (g : C^∞⟮𝓘(ℝ, V), X; ℝ⟯) (e : Chart n X) {d : ℕ}
    (ha : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X g) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ)) :
    ∀ z ∈ e.val.target, let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X g) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) := by
  exact hw.projection_of_ae g e ha

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.projection_of_ae
