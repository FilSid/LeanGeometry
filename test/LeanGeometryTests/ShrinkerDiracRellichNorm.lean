module

import LeanGeometry.Bridges.Kahler.DiracRellichNorm
import Mathlib.Util.AssertNoSorry

open KAWA LeanGeometry.Kahler MeasureTheory Set
open scoped ComplexOrder ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w : ↥(closedForms n X)}

local notation "V" => (Fin n → ℂ)
variable {hw : IsPositiveForm w} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯}
private local instance : MeasurableSpace X := borel X

example (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      let s := ∑ I, ∫ z in K, ‖u.coeff e z I‖ ^ 2 ∂μ
      let q := ∫ x in e.val ⁻¹' K ∩ e.val.source, (u.pair u x).re ∂(hw.weightedVolume f)
      c * s ≤ q ∧ q ≤ C * s :=
  PolySection.exists_setIntegral_pair_chart_bounds μ e hK hKt

example (μ : Measure V) [μ.IsAddHaarMeasure] (e : Chart n X)
    {K : Set V} (hK : IsCompact K) (hKt : K ⊆ e.val.target) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      let s := ∑ I, ∫ z in K, ‖u.coeff e z I‖ ^ 2 ∂μ
      c * s ≤ ‖u‖ ^ 2 ∧
      ((∀ x ∉ e.val ⁻¹' K ∩ e.val.source, (u.pair u x).re = 0) → ‖u‖ ^ 2 ≤ C * s) :=
  PolySection.exists_norm_chart_bounds μ e hK hKt

example (μ : Measure V) [μ.IsAddHaarMeasure] {η : Type*} [Fintype η]
    (e : η → Chart n X) (K : η → Set V)
    (hK : ∀ i, IsCompact (K i)) (hKt : ∀ i, K i ⊆ (e i).val.target)
    (hcover : univ ⊆ ⋃ i, (e i).val.symm '' K i) :
    ∃ C > (0 : ℝ), ∀ u : PolySection hw f,
      ‖u‖ ^ 2 ≤ C * ∑ i, ∑ I, ∫ z in K i, ‖u.coeff (e i) z I‖ ^ 2 ∂μ :=
  PolySection.exists_norm_sq_le_sum_chart_integrals μ e K hK hKt hcover

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_chart_integral_bounds_of_posDef
assert_no_sorry LeanGeometry.Kahler.PolySection.exists_setIntegral_pair_chart_bounds
assert_no_sorry LeanGeometry.Kahler.PolySection.exists_norm_chart_bounds
assert_no_sorry LeanGeometry.Kahler.PolySection.exists_norm_sq_le_sum_chart_integrals
