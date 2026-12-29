module

import LeanGeometry.Bridges.Kahler.EquivariantVolumeLocal
import Mathlib.Util.AssertNoSorry

/-! # Variation of a tilt with a compactly supported test -/

open LeanGeometry.Kahler KAWA MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (H D p χ : FunR)
    (hχ : HasCompactSupport χ) (t : ℝ) (hp : IsPositiveForm (b + t • ddC n X p))
    (hh : ∀ x, hp.gradientPair (H + t • D) p x = 2 * D x) :
    let μ := riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive w hw)
    let S (s : ℝ) (x : X) := Real.exp (-(H x + s * D x)) *
      mixedDensity w (fun _ ↦ b + s • ddC n X p) x
    HasDerivAt (fun s ↦ ∫ x, χ x * S s x ∂μ)
      (-(∫ x, hp.gradientPair χ p x * S t x ∂μ) / 2) t :=
  hw.hasDerivAt_tilted_volume_test b H D p χ hχ t hp hh

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_tilted_volume_test
