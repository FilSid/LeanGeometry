module

import LeanGeometry.Geometry.Kahler.ProjectedLimit
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory
open scoped Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "q" => euclideanModelEquiv n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (f G p : FunR) (e : Chart n X) {a : ℝ} {d : ℕ} (L : V → M)
    (ha : ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      let P := (metricMatrix w e z)⁻¹ * L z
      L z = metricMatrix (ddC n X p) e z ∧ P ^ 2 = P ∧ P.trace = (d : ℂ))
    (hg : ∀ z ∈ e.val.target,
      let Q := hw.chartGradient f e z
      fderiv ℝ (G ∘ e.val.symm) z Q = 2 * a * G (e.val.symm z) ∧
      ∀ v, fderiv ℝ (G ∘ e.val.symm) z v = 2 * (star Q ⬝ᵥ (L z *ᵥ v)).re) :
    ∀ z ∈ e.val.target,
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P ∧ P.trace = (d : ℂ) ∧
      hw.chartGradient G e z = P *ᵥ hw.chartGradient f e z ∧
      hw.gradientSq G (e.val.symm z) = 2 * a * G (e.val.symm z) := by
  exact hw.gradientSq_of_ae_projection f G p e L ha hg

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.gradientSq_of_ae_projection
