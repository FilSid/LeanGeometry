module

import LeanGeometry.Bridges.Kahler.PrimitiveVolumeWeight
import Mathlib.Util.AssertNoSorry

/-! # Diagonal mixed weights yield the normalized volume measure -/

open LeanGeometry.Kahler
open KAWA Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (hb : IsPositiveForm b)
    {c : ℝ} (hc : 0 ≤ c) :
    μ(w,hw).withDensity (fun x ↦ ENNReal.ofReal (c * mixedDensity w (fun _ ↦ b) x)) =
      ENNReal.ofReal c • μ(b,hb) :=
  IsPositiveForm.withDensity_mixed_const hw hb hc

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.withDensity_mixed_const
