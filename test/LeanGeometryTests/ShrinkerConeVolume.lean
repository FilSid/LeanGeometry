module

import LeanGeometry.Bridges.Kahler.ConeVolume
import Mathlib.Util.AssertNoSorry

/-! # Reference-independent canonical volume on the regular locus -/

open KAWA MeasureTheory Filter LeanGeometry.Kahler
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w b : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (Ω : PositiveVolume n X) (p : FunR) :
    hw.measureOfVolume hw.volume =
      riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw) ∧
    hw.measureOfVolume (scaleVolume Ω p) =
      (hw.measureOfVolume Ω).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (p x))) :=
  ⟨hw.measureOfVolume_volume, hw.measureOfVolume_scaleVolume Ω p⟩

-- The measure on the right can use a second metric.
example (hw : IsPositiveForm w) (hb : IsPositiveForm b) (f : FunR) (Ω : PositiveVolume n X) :
    hw.weightedVolume f = (hb.measureOfVolume Ω).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-hw.conePotential f Ω x))) := by
  rw [hw.measureOfVolume_independent hb Ω, hw.weightedVolume_eq_withDensity f Ω]

example (hw : IsPositiveForm w) (hb : IsPositiveForm b) (f : FunR)
    (Ω : PositiveVolume n X) {c : ℝ}
    (hc : ∀ᵐ x ∂(hw.weightedVolume f), hw.conePotential f Ω x = c + f x) :
    riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive w hw) =
      ENNReal.ofReal (Real.exp (-c)) • hb.measureOfVolume Ω := by
  rw [hw.measureOfVolume_independent hb Ω]
  exact hw.volume_eq_smul_of_ae_conePotential_eq f Ω hc

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_volume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_scaleVolume
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.measureOfVolume_independent
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.weightedVolume_eq_withDensity
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.volume_eq_smul_of_ae_conePotential_eq
