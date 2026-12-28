module

import LeanGeometry.Bridges.Kahler.GradientDivergence
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory LeanGeometry.Kahler
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
  {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

omit [T2Space X] [SigmaCompactSpace X] in
example (hw : IsPositiveForm w) (p : X) {x : X} (hx : x ∈ (chartAt V p).source) :
    chartGramMatrix (realMetricOfPositive w hw) p x =
      realGram ((chartModelBasis (EuclideanSpace ℂ (Fin n))).map
        (euclideanModelEquiv n).symm.toLinearEquiv) (metricMatrix w (achart V p) (chartAt V p x)) :=
  hw.chartGramMatrix_eq_realGram p hx

omit [T2Space X] [SigmaCompactSpace X] in
example (hw : IsPositiveForm w) (p : X) {z : V} (hz : z ∈ (chartAt V p).target) :
    fderiv ℝ (fun y ↦ Real.log (chartDensityOnE (realMetricOfPositive w hw) p
      (euclideanModelEquiv n y))) z =
      fderiv ℝ (fun y ↦ Real.log (metricMatrix w (achart V p) y).det.re) z :=
  hw.fderiv_log_chartDensityOnE p hz

example (hw : IsPositiveForm w) (t p : FunR) (ht : HasCompactSupport t) :
    (∫ x, let e := achart V x
          let z := e.val x
          t x * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
            hw.gradientPair t p x
      ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw))) = 0 :=
  hw.integral_scaledGradient_divergence t p ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartGramMatrix_eq_realGram
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_scaledGradient_divergence
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.fderiv_log_chartDensityOnE
