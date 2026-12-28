module

import LeanGeometry.Bridges.Kahler.PrimitiveTransgression
import Mathlib.Util.AssertNoSorry

/-! # One intermediate form for a compactly supported trace test -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Equiv Function Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (S : Finset (Fin n)) (t p : FunR) (ht : HasCompactSupport t)
    (hA : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i (e : Chart n X) z, z ∈ e.val.target →
      (metricMatrix (A i + s • (if i ∈ S then 0 else ddC n X p)) e z).PosSemidef) :
    let B := fun i ↦ if i ∈ S then 0 else ddC n X p
    let C := fun i ↦ if i ∈ S then 0 else ddC n X t
    ∃ s ∈ Ioo (0 : ℝ) 1,
      let L := fun x ↦ deriv (fun r : ℝ ↦ mixedDensity w (A + s • B + r • C) x) 0
      Integrable (fun x ↦ p x * L x) μ(w,hw) ∧
        (∫ x, t x * mixedDensity w (A + B) x ∂μ(w,hw)) =
          (∫ x, t x * mixedDensity w A x ∂μ(w,hw)) + ∫ x, p x * L x ∂μ(w,hw) :=
  IsPositiveForm.exists_mixed_transgression hw A S t p ht hA

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_mixed_transgression
