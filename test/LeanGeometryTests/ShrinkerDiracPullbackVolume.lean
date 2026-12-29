module

import LeanGeometry.Bridges.Kahler.DiracPullbackVolume
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory Set LeanGeometry.Kahler
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {E : X ≃ₜ X}

example (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯)
    (μ : Measure (Fin n → ℂ)) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace X := borel X
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {S : Set X}, MeasurableSet S → S ⊆ e.val.source →
      hw.weightedVolume f S =
        ∫⁻ z in e.val '' S, ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z)) ∂μ :=
  hw.exists_weightedVolume_chart_mass f μ

example (hw : IsPositiveForm w) (hf : ∀ x, f (E x) = f x)
    (hi : ∀ (e q : Chart n X) z, z ∈ e.val.target → E (e.val.symm z) ∈ q.val.source →
      let H := q.val ∘ E ∘ e.val.symm
      ContDiffAt ℂ ω H z ∧ ∀ a b, w.val e z ![a, b] =
        w.val q (H z) ![fderiv ℂ H z a, fderiv ℂ H z b]) :
    letI : MeasurableSpace X := borel X
    MeasurePreserving E (hw.weightedVolume f) (hw.weightedVolume f) :=
  hw.measurePreserving_weightedVolume hf hi

assert_no_sorry IsPositiveForm.exists_weightedVolume_chart_mass
assert_no_sorry IsPositiveForm.measurePreserving_weightedVolume
