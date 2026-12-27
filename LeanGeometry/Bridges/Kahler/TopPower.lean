module

public import LeanGeometry.Geometry.Kahler.TopPower

/-! # The top power and the Riemannian and positive volume measures -/

public section
namespace KAWA
open MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w b a : ↥(closedForms n X)}
local notation "J" => realEuclideanModel n
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
local notation "μ(" h ")" => riemannianVolumeMeasure J X (realMetric h)

theorem topPowerIntegral_eq_volume (hw : IsKahler w) (hb : IsKahler b) :
    topPowerIntegral hw b = (n.factorial : ℝ) * ∫ _ : X, (1 : ℝ) ∂μ(hb) := by
  rw [integral_realMetric_eq_integral_det_ratio hw hb]
  simp only [mul_one, topPowerIntegral, relativeDet]

theorem integral_kahlerVolume_one (hw : IsKahler w) (hb : IsKahler b) :
    (∫ _ : X, (1 : ℝ) ∂(positiveVolumeMeasure hw (kahlerVolume b hb))) =
      topPowerIntegral hw b := by
  rw [integral_positiveVolumeMeasure_eq_integral_realMetric, topPowerIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [mul_one]
  rw [← realMetric_volumeDensity_exp hw hb, realMetric_volumeDensity hw hb]
  rfl

end KAWA
