module

import LeanGeometry.Bridges.Kahler.PrimitiveMass
import Mathlib.Util.AssertNoSorry

/-! # Mixed mass on a compact fiber -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Equiv Function Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := J) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) (A : Fin n → ↥(closedForms n X))
    (hA : ∀ i (e : Chart n X) z, z ∈ e.val.target → (metricMatrix (A i) e z).PosSemidef)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (p : Fin n → FunR) (he : ∀ i, A i = c i • w + ddC n X (p i)) :
    (∫ x, mixedDensity w A x ∂μ(w,hw)) = (∏ i, c i) * μ(w,hw).real univ :=
  IsPositiveForm.integral_mixedDensity_of_exact hw A hA c hc p he

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_mixedDensity_of_exact
