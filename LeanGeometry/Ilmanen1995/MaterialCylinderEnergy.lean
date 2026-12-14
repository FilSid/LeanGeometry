module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrating material energies over open-ball cylinders -/

namespace LeanGeometry.Ilmanen1995

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

/-- Uniform mass on compact material sets controls the real space and time
integrals on an open-ball cylinder whose material preimage lies in one
compact set. This uses the closed time window only. -/
public theorem integrable_on_material_openBall_cylinder_of_compact_control
    {P E : Type*} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P] [PseudoMetricSpace E]
    (μ : Kernel ℝ P) [IsSFiniteKernel μ] (X : ℝ × P → E)
    {a b : ℝ} (hab : a ≤ b) (y : E) (r : ℝ)
    (hBall : MeasurableSet {z : ℝ × P | X z ∈ Metric.ball y r})
    {K : Set P} (hK : IsCompact K)
    (hInto : ∀ s ∈ Icc a b, ∀ x, X (s,x) ∈ Metric.ball y r → x ∈ K)
    (hMass : ∀ K : Set P, IsCompact K → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ s ∈ Icc a b, μ s K ≤ C)
    (A₂ : ℝ × P → ℝ) (hA : ContinuousOn A₂ (Icc a b ×ˢ (univ : Set P)))
    (hA₀ : ∀ z ∈ Icc a b ×ˢ (univ : Set P), 0 ≤ A₂ z) :
    let B (s : ℝ) := {p | X (s, p) ∈ Metric.ball y r}
    let A (s : ℝ) := ∫ p in B s, A₂ (s, p) ∂(μ s)
    (∀ s ∈ Icc a b, IntegrableOn (fun p ↦ A₂ (s, p)) (B s) (μ s)) ∧
      IntervalIntegrable A volume a b ∧
      (∫ s in a..b, A s) =
        ∫ z in {z | z.1 ∈ Ioc a b ∧ X z ∈ Metric.ball y r},
          A₂ z ∂((volume : Measure ℝ) ⊗ₘ μ) := by
  intro B A
  obtain ⟨L,hL,hBound⟩ := hMass K hK
  have hB (s : ℝ) : MeasurableSet (B s) :=
    (measurable_const.prodMk measurable_id) hBall
  have hSB (s : ℝ) (hs : s ∈ Icc a b) : B s ⊆ K := fun p hp ↦ hInto s hs p hp
  refine ⟨?_, ?_⟩
  · intro s hs
    have hc : ContinuousOn (fun p ↦ A₂ (s,p)) K :=
      hA.comp (continuous_const.prodMk continuous_id).continuousOn (fun p _ ↦ ⟨hs,mem_univ _⟩)
    exact hc.integrableOn_of_subset_isCompact hK (hB s) (hSB s hs)
      ((measure_mono (hSB s hs)).trans_lt ((hBound s hs).trans_lt hL)).ne
  let C := {z : ℝ × P | z.1 ∈ Ioc a b ∧ X z ∈ Metric.ball y r}
  have hC : MeasurableSet C := (measurable_fst measurableSet_Ioc).inter hBall
  have hSub : C ⊆ Icc a b ×ˢ K := fun z hz ↦
    ⟨Ioc_subset_Icc_self hz.1, hInto _ (Ioc_subset_Icc_self hz.1) _ hz.2⟩
  have hFin : ((volume : Measure ℝ) ⊗ₘ μ) C < ⊤ := by
    apply (measure_mono hSub).trans_lt
    rw [Measure.compProd_apply_prod measurableSet_Icc hK.measurableSet]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ L) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hBound s hs
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top hL measure_Icc_lt_top
  have hW : Integrable (C.indicator A₂) ((volume : Measure ℝ) ⊗ₘ μ) :=
    ((hA.mono (prod_mono_right (subset_univ K))).integrableOn_of_subset_isCompact
      (isCompact_Icc.prod hK) hC hSub hFin.ne).integrable_indicator hC
  have hSlice : (fun s ↦ ∫ p, C.indicator A₂ (s,p) ∂(μ s)) = (Ioc a b).indicator A := by
    funext s
    by_cases hs : s ∈ Ioc a b
    · rw [indicator_of_mem hs]
      change _ = ∫ p in B s, A₂ (s,p) ∂(μ s)
      rw [← integral_indicator (hB s)]
      apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      change C.indicator A₂ (s,p) = (B s).indicator (fun x ↦ A₂ (s,x)) p
      by_cases hp : p ∈ B s
      · rw [indicator_of_mem (show (s,p) ∈ C from ⟨hs,hp⟩), indicator_of_mem hp]
      · rw [indicator_of_notMem (show (s,p) ∉ C from fun hz ↦ hp hz.2), indicator_of_notMem hp]
    · rw [indicator_of_notMem hs]
      have hz (p : P) : (s,p) ∉ C := fun h ↦ hs h.1
      simp only [indicator_of_notMem (hz _), integral_zero]
  have hNorm (z : ℝ × P) : ‖C.indicator A₂ z‖ = C.indicator A₂ z := by
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz, Real.norm_of_nonneg (hA₀ z ⟨(hSub hz).1, mem_univ _⟩)]
    · rw [indicator_of_notMem hz, norm_zero]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, ← integrable_indicator_iff measurableSet_Ioc,
      ← hSlice]
    have h := ((Measure.integrable_compProd_iff hW.aestronglyMeasurable).mp hW).2
    simpa only [hNorm] using h
  · rw [intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc,
      ← hSlice, ← Measure.integral_compProd hW, integral_indicator hC]

end LeanGeometry.Ilmanen1995
