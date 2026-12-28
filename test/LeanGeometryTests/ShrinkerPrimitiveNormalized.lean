module

import LeanGeometry.Bridges.Kahler.PrimitiveNormalized
import Mathlib.Util.AssertNoSorry

/-! # Normalized horizontal transgression for a holomorphic submersion -/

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
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let π := q ∘ u
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun y ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm y))).trace.re
    let Q := ∑ i, ddC n X (smoothProjectionSq u hu i)
    let A := fun s : ℝ ↦ ε • w + s • ddC n X p
    let G := fun x ↦ (ε ^ r)⁻¹ * horizontalMixedDensity w Q (A 1) S x
    Integrable (fun x ↦ η (π x) * G x) μ(w,hw) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1,
        let W := fun x ↦ (ε ^ r)⁻¹ * horizontalMixedDensity w Q (A s) T x
        Integrable (fun x ↦ W x * (p x * ψ (π x))) μ(w,hw) ∧
          (∫ x, η (π x) * G x ∂μ(w,hw)) =
          ε * (∫ x, η (π x) * horizontalMixedDensity w Q w S x ∂μ(w,hw)) +
          ∫ x, W x * (p x * ψ (π x)) ∂μ(w,hw) :=
  IsPositiveForm.exists_normalized_transgression hw σ hd S T hS hT u hu hs η hc hε p hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_normalized_transgression
