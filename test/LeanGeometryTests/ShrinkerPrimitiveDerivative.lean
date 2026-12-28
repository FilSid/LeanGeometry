module

import LeanGeometry.Bridges.Kahler.PrimitiveDerivative
import Mathlib.Util.AssertNoSorry

/-! # Distributional stationarity of the background vertical measure -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder Distributions

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "q" => euclideanModelEquiv d
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact ((q ∘ u) ⁻¹' K))
    (v : E) (η : 𝓓(B, ℝ)) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let W := horizontalMixedDensity w Q w T
    (∫ x, W x * fderiv ℝ η (π x) v ∂μ(w,hw)) = 0 :=
  IsPositiveForm.integral_vertical_derivative_eq_zero hw σ hd S T hS hT u hu hs hproper v η

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_vertical_derivative_eq_zero
