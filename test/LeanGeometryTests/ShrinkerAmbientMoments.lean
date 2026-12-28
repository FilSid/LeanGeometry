module

import LeanGeometry.Bridges.Kahler.AmbientMoments
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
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

example (hw : IsPositiveForm w) (f : FunR)
    (hj : IsOpenEmbedding j) (hF : ∀ x, F (j x) = f x)
    (hG : ∀ x, G (j x) = Real.sqrt (hw.gradientSq f x)) :
    hw.HasFiniteGradientMoments f ↔
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y, ENNReal.ofReal (G y ^ q) *
          ENNReal.ofReal (Real.exp (-F y)) ∂(μ.map j)) < ⊤ :=
  hw.hasFiniteGradientMoments_iff_map_normalized f hj hF hG

example (hw : IsPositiveForm w) (f : FunR)
    (hj : IsOpenEmbedding j) (hF : ∀ x, F (j x) = f x)
    (hG : ∀ x, G (j x) = Real.sqrt (hw.gradientSq f x)) :
    hw.HasFiniteGradientMoments f ↔
      letI : MeasurableSpace X := borel X
      letI : MeasurableSpace Y := borel Y
      let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
      ∀ q : ℝ, 0 ≤ q →
        (∫⁻ y, ENNReal.ofReal (G y ^ q) *
          ENNReal.ofReal (Real.exp (-F y)) ∂((n.factorial : ℝ≥0∞) • μ.map j)) < ⊤ :=
  hw.hasFiniteGradientMoments_iff_map f hj hF hG

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasFiniteGradientMoments_iff_map_normalized
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasFiniteGradientMoments_iff_map
