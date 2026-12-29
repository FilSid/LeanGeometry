module

import LeanGeometry.Bridges.Kahler.ShrinkerMeasureZero
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open LeanGeometry.Kahler.IsPositiveForm
open KAWA MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions Topology ENNReal

attribute [local instance] realEuclideanModel_manifold
variable {n r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin 0)
local notation "q" => euclideanModelEquiv 0
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) [Nonempty X]
    (σ : Fin n ≃ Fin 0 ⊕ Fin r)
    (u : X → V(0)) (B : Opens E)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (hrange : ∀ x, q (u x) ∈ B) :
    letI : MeasurableSpace X := borel X
    let π := q ∘ u
    ∃ c : ℝ, 0 < c ∧ μ(w,hw).map π = ENNReal.ofReal c • (MeasureTheory.volume.restrict B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ p : FunR, ∀ hp : IsPositiveForm (ε • w + ddC n X p),
        ENNReal.ofReal ((ε ^ r)⁻¹) • μ(ε • w + ddC n X p,hp).map π = μ(w,hw).map π :=
  hw.exists_measure_eq_of_zero_base σ u B hproper hrange

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_measure_eq_of_zero_base
