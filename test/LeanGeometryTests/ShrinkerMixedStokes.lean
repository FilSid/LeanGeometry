module

import LeanGeometry.Bridges.Kahler.MixedStokes
import Mathlib.Util.AssertNoSorry

/-! # Mixed regular-locus integration by parts -/

open LeanGeometry.Kahler KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (n + 1) → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms (n + 1) X)}
local notation "V" => (Fin (n + 1) → ℂ)
local notation "J" => realEuclideanModel (n + 1)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (g : Fin n → FunR)
    (hg : ∀ i (e : Chart (n + 1) X) z, z ∈ e.val.target →
      (metricMatrix (ddC _ X (g i)) e z).PosSemidef)
    (t p : FunR) (ht : HasCompactSupport t) :
    let μ := riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw)
    let B := fun i ↦ ddC _ X (g i)
    (∫ x, t x * mixedDensity w (Fin.cons (ddC _ X p) B) x ∂μ) =
      ∫ x, p x * mixedDensity w (Fin.cons (ddC _ X t) B) x ∂μ :=
  hw.integral_mixedDensity_ddC_comm (fun i ↦ ddC _ X (g i)) hg t p ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_mixedDensity_ddC_comm
