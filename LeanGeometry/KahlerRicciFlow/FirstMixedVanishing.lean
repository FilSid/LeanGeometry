module

public import LeanGeometry.KahlerRicciFlow.FlowVolume
public import LeanGeometry.Geometry.Kahler.FirstMixedIntegral

/-! # The first mixed intersection for a flow of bounded volume -/

public section
namespace KAWA
open Matrix MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w₀ a : ↥(closedForms n X)} {w : ℝ → ↥(closedForms n X)}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Page 79, for every representative of c₁(K_X) and every positive dimension. -/
theorem IsKahlerRicciFlowOn.firstMixed_zero_of_bounded_volume
    (hw : IsKahlerRicciFlowOn w₀ w ⊤) (hn : 0 < n) (h₀ : IsKahler w₀)
    (ha : classOf n X a = -firstChernClass w₀ h₀)
    {C : ℝ} (hC : ∀ (s : ℝ) (hs : 0 ≤ s), kahlerMetricVolume
      (hw.kahler_at_time hs ENNReal.ofReal_lt_top) ≤ C) :
    firstMixedIntegral hn h₀ a = 0 := by
  have hs : classOf n X ((2 * Real.pi) • a) = -((2 * Real.pi) • firstChernClass w₀ h₀) := by
    rw [map_smul, ha, smul_neg]
  have h := hw.integral_slope_zero_of_bounded_volume h₀ hs hC
  rw [map_smul] at h
  change (∫ x, 2 * Real.pi * metricTrace h₀ a x ∂(riemannianVolumeMeasure
    (realEuclideanModel n) X (realMetric h₀))) = 0 at h
  rw [integral_const_mul] at h
  rw [firstMixedIntegral_eq, (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero two_ne_zero Real.pi_ne_zero), zero_div, mul_zero]

end KAWA
