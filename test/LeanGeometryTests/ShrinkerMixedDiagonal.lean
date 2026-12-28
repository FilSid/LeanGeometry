module

import LeanGeometry.Bridges.Kahler.MixedDiagonal
import Mathlib.Util.AssertNoSorry

/-! # A single Hessian slot against a repeated background -/

open LeanGeometry.Kahler KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (p : FunR) (x : X) :
    let e := achart V x
    let z := e.val x
    ((n + 1 : ℕ) : ℝ) * mixedDensity w (Fin.cons (ddC _ X p) (fun _ ↦ w)) x =
      ((metricMatrix w e z)⁻¹ * metricMatrix (ddC _ X p) e z).trace.re :=
  hw.mixedDensity_one_slot _ x

example (hw : IsPositiveForm w) (t p : FunR) (ht : HasCompactSupport t) (hp : HasCompactSupport p) :
    let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
    (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) (fun _ ↦ w)) x ∂μ) =
      ∫ x, p x * mixedDensity w (Fin.cons (ddC _ X t) (fun _ ↦ w)) x ∂μ :=
  hw.integral_mixedDensity_diagonal hw t p ht hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.mixedDensity_one_slot
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_mixedDensity_diagonal
