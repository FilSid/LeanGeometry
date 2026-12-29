module

import LeanGeometry.Bridges.Kahler.DiracVolume
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory Set
open scoped ContDiff ENNReal Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ c > (0 : ℝ), ∀ e : Chart n X,
      (hw.measureOfVolume Ω).restrict e.val.source =
        ((μ.restrict e.val.target).withDensity
          (fun z ↦ ENNReal.ofReal (c * Ω.density e z))).map e.val.symm :=
  hw.exists_measureOfVolume_chart_model Ω μ

example (hw : IsPositiveForm w) (f : FunR) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {K : Set V}, MeasurableSet K → K ⊆ e.val.target →
      (hw.weightedVolume f).restrict (e.val ⁻¹' K ∩ e.val.source) =
        ((μ.restrict K).withDensity
          (fun z ↦ ENNReal.ofReal (c * Real.exp (chartLogWeight w f e z)))).map e.val.symm :=
  hw.exists_weightedVolume_chart_model f μ

example (hw : IsPositiveForm w) (f : FunR) (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ c > (0 : ℝ), ∀ (e : Chart n X) {K : Set V}, MeasurableSet K → K ⊆ e.val.target →
      ∀ {g : X → ℂ}, Measurable g →
        (∫ x in e.val ⁻¹' K ∩ e.val.source, g x ∂(hw.weightedVolume f)) =
          (c : ℂ) * (∫ z in K, (Real.exp (chartLogWeight w f e z) : ℂ) * g (e.val.symm z) ∂μ) ∧
        (IntegrableOn g (e.val ⁻¹' K ∩ e.val.source) (hw.weightedVolume f) ↔
          IntegrableOn (fun z ↦ (Real.exp (chartLogWeight w f e z) : ℂ) * g (e.val.symm z)) K μ) := by
  obtain ⟨c, hc, hchart⟩ := hw.exists_setIntegral_weightedVolume_chart_model f μ
  refine ⟨c, hc, fun e K hK hKt g hg ↦ ?_⟩
  simpa only [Complex.real_smul] using hchart e hK hKt hg.stronglyMeasurable

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_measureOfVolume_chart_model
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_weightedVolume_chart_model
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_setIntegral_weightedVolume_chart_model
