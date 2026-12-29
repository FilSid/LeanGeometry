module

import LeanGeometry.Bridges.Kahler.SmoothLimit
import Mathlib.Util.AssertNoSorry

/-! The smooth representative equals the original global potential pointwise. -/

open LeanGeometry.Kahler
open MeasureTheory TopologicalSpace Matrix KAWA Set Filter IsManifold
open scoped Distributions ContDiff ComplexOrder Topology Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "q" => euclideanModelEquiv n

example (hw : IsPositiveForm w)
    {g : X → ℝ} (hg : Continuous g) (L : Chart n X → V → M)
    (hL : ∀ e z, z ∈ e.val.target → (L e z).IsHermitian)
    {b : ℝ} (ht : ∀ e, ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
      let z := (euclideanModelEquiv n).symm y
      ((metricMatrix w e z)⁻¹ * L e z).trace.re = b)
    (he : ∀ (e : Chart n X) (v : V), let D := potentialDomain e ⊤
      let H (y : E) := 2 * (star v ⬝ᵥ (L e ((euclideanModelEquiv n).symm y) *ᵥ v)).re
      LocallyIntegrableOn H D MeasureTheory.volume ∧ ∀ η : 𝓓(D, ℝ),
        (∫ y, weakLevi η (q v) y * g ((euclideanChart e).symm y)) = ∫ y, η y * H y) :
    ∃ p : C^∞⟮𝓘(ℝ, V), X; ℝ⟯, ⇑p = g ∧ ∀ e,
      ∀ᵐ y ∂MeasureTheory.volume.restrict (potentialDomain e ⊤),
        let z := (euclideanModelEquiv n).symm y
        L e z = metricMatrix (ddC n X p) e z :=
  hw.smooth_of_weak_metric_trace hg L hL ht he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.smooth_of_weak_metric_trace
