module

import LeanGeometry.Bridges.Kahler.PrimitiveVerticalTest
import Mathlib.Util.AssertNoSorry

/-! # Independence of smooth test integrals of the normalized vertical density -/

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
    (σ : Fin n ≃ Fin d ⊕ Fin r) (T : Finset (Fin n)) (hT : T.card = d)
    (u : X → V(d))
    (hu : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (u ∘ e.val.symm) z)
    (hs : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (u ∘ e.val.symm) z))
    {B : Opens E} (η : 𝓓(B, ℝ)) (hc : IsCompact ((q ∘ u) ⁻¹' tsupport η))
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let π := q ∘ u
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := ε • w + ddC n X p
    (∫ x, ((ε ^ r)⁻¹ * horizontalMixedDensity w Q A T x) * η (π x) ∂μ(w,hw)) =
      ∫ x, horizontalMixedDensity w Q w T x * η (π x) ∂μ(w,hw) :=
  IsPositiveForm.integral_normalized_vertical_eq hw σ T hT u hu hs η hc hε p hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_normalized_vertical_eq
