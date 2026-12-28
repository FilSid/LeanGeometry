module

import LeanGeometry.Bridges.Kahler.GradientDivergence
import Mathlib.Util.AssertNoSorry

open KAWA MeasureTheory LeanGeometry.Kahler
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

example (hw : IsPositiveForm w) (t p : FunR) (ht : HasCompactSupport t) :
    (∫ x, let e := achart V x
          let z := e.val x
          t x * (2 * ((metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z).trace.re) +
            hw.gradientPair t p x
      ∂(riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw))) = 0 :=
  hw.integral_scaledGradient_divergence t p ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_scaledGradient_divergence
