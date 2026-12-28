module

import LeanGeometry.Geometry.Kahler.ConeMeasure
import Mathlib.Util.AssertNoSorry

/-! Extend the regular-locus comparison to a common positive global constant. -/

open LeanGeometry.Kahler MeasureTheory Real

example {X : Type*} [MeasurableSpace X] {V Ω : Measure X} {S : Set X} {f φ : X → ℝ}
    (hV : V Sᶜ = 0) (hΩ : Ω Sᶜ = 0) (hf : Measurable f)
    (hc : ∃ c : ℝ, ∀ x ∈ S, φ x = c + f x)
    (hw : (V.restrict S).withDensity (fun x ↦ ENNReal.ofReal (exp (-f x))) =
      (Ω.restrict S).withDensity (fun x ↦ ENNReal.ofReal (exp (-φ x)))) :
    ∃ C : ℝ, 0 < C ∧ V = ENNReal.ofReal C • Ω := by
  obtain ⟨c, he⟩ := hc
  exact ⟨exp (-c), exp_pos _, volume_eq_smul_of_weighted_eq hV hΩ hf he hw⟩

assert_no_sorry LeanGeometry.Kahler.volume_eq_smul_of_weighted_eq
