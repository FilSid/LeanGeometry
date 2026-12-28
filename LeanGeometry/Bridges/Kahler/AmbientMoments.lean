module

public import LeanGeometry.Bridges.Kahler.GradientMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Gradient moments on the affine cone

Use the extension by zero of the regular top wedge. The values assigned
to the gradient norm on the singular set may be chosen freely.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA MeasureTheory Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)} [TopologicalSpace Y]
    {j : X → Y} {F G : Y → ℝ}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The normalized moment condition passes through the inclusion
of the regular locus and its pushforward measure. -/
theorem hasFiniteGradientMoments_iff_map_normalized (hw : IsPositiveForm w) (f : FunR)
    (hj : IsOpenEmbedding j) (hF : ∀ x, F (j x) = f x)
    (hG : ∀ x, G (j x) = Real.sqrt (hw.gradientSq f x)) :
    hw.HasFiniteGradientMoments f ↔
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y, ENNReal.ofReal (G y ^ q) *
          ENNReal.ofReal (Real.exp (-F y)) ∂(μ.map j)) < ⊤ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  unfold HasFiniteGradientMoments
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_
  rw [hj.measurableEmbedding.lintegral_map]
  simp only [hF, hG]

/-- The ambient moment condition for the regular top wedge extended
by zero is equivalent to the normalized condition on the regular locus. -/
theorem hasFiniteGradientMoments_iff_map (hw : IsPositiveForm w) (f : FunR)
    (hj : IsOpenEmbedding j) (hF : ∀ x, F (j x) = f x)
    (hG : ∀ x, G (j x) = Real.sqrt (hw.gradientSq f x)) :
    hw.HasFiniteGradientMoments f ↔
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y, ENNReal.ofReal (G y ^ q) *
          ENNReal.ofReal (Real.exp (-F y)) ∂((n.factorial : ℝ≥0∞) • μ.map j)) < ⊤ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  rw [hw.hasFiniteGradientMoments_iff_factorial_smul]
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ ?_
  rw [← Measure.map_smul _ hj.continuous.measurable.aemeasurable, hj.measurableEmbedding.lintegral_map]
  simp only [hF, hG]

end LeanGeometry.Kahler.IsPositiveForm
