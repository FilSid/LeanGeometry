module

import LeanGeometry.Bridges.Kahler.PrimitiveInterpolation
import Mathlib.Util.AssertNoSorry

/-! # Stokes against a horizontal base cutoff along the positive smooth segment -/

open LeanGeometry.Kahler
open KAWA Matrix MeasureTheory Filter Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ComplexOrder

attribute [local instance] realEuclideanModel_manifold
variable {n d r : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [SigmaCompactSpace X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯
local notation "μ(" a "," h ")" =>
  riemannianVolumeMeasure (I := realEuclideanModel n) (M := X) (realMetricOfPositive a h)

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

example (hw : IsPositiveForm w) {P : ↥(closedForms n X)}
    (hP : IsPositiveForm (w + P)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsPositiveForm (w + s • P) :=
  IsPositiveForm.positive_segment hw hP hs

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.positive_segment

example (hw : IsPositiveForm w)
    (σ : Fin n ≃ Fin d ⊕ Fin r) (hd : 0 < d)
    (S T : Finset (Fin n)) (hS : S.card = d - 1) (hT : T.card = d)
    (Q : ↥(closedForms n X))
    (hQ : ∀ (e : Chart n X) z, z ∈ e.val.target → (metricMatrix Q e z).PosSemidef)
    (χ : FunR) (hχ : HasCompactSupport χ) (ψ : X → ℝ)
    (hframe : ∀ x, ∃ (e : Chart n X) (z : V) (J : Matrix (Fin n) (Fin n) ℂ)
      (Z : Matrix (Fin d) (Fin d) ℂ), z ∈ e.val.target ∧ e.val.symm z = x ∧
        Function.Injective J.mulVec ∧
        (Jᴴ * metricMatrix Q e z * J).submatrix σ.symm σ.symm = fromBlocks 1 0 0 0 ∧
        (Jᴴ * metricMatrix (ddC n X χ) e z * J).submatrix σ.symm σ.symm =
          fromBlocks Z 0 0 0 ∧ Z.trace.re = ψ x)
    {ε : ℝ} (hε : 0 < ε) (p : FunR) (hp : IsPositiveForm (ε • w + ddC n X p)) :
    let A := fun s : ℝ ↦ ε • w + s • ddC n X p
    let G := horizontalMixedDensity w Q (A 1) S
    Integrable (fun x ↦ χ x * G x) μ(w,hw) ∧
      ∃ s ∈ Ioo (0 : ℝ) 1,
        let W := horizontalMixedDensity w Q (A s) T
        Integrable (fun x ↦ W x * (p x * ψ x)) μ(w,hw) ∧
          (∫ x, χ x * G x ∂μ(w,hw)) =
          ε ^ (r + 1) * (∫ x, χ x * horizontalMixedDensity w Q w S x ∂μ(w,hw)) +
          ∫ x, W x * (p x * ψ x) ∂μ(w,hw) :=
  IsPositiveForm.exists_horizontal_transgression hw σ hd S T hS hT Q hQ χ hχ ψ hframe hε p hp

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_horizontal_transgression
