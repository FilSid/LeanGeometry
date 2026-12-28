module

import LeanGeometry.Bridges.Kahler.PrimitiveAffine
import Mathlib.Util.AssertNoSorry

/-! # Vertical measure paired with an affine multiple of a base trace -/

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
    {B : Opens E} (η : 𝓓(B, ℝ)) (hc : IsCompact ((q ∘ u) ⁻¹' tsupport η))
    (f : V(d) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hlin : ∀ y, fderiv ℝ (fderiv ℝ f) y = 0) :
    let π := q ∘ u
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun y ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm y))).trace.re
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let W := horizontalMixedDensity w Q w T
    Integrable (fun x ↦ W x * (f (u x) * ψ (π x))) μ(w,hw) ∧
      (∫ x, W x * (f (u x) * ψ (π x)) ∂μ(w,hw)) = 0 :=
  IsPositiveForm.integral_vertical_affine_trace_eq_zero hw σ hd S T hS hT u hu hs η hc f hf hlin

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.integral_vertical_affine_trace_eq_zero
