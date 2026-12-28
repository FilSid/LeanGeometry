module

public import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Chain rule for the regular-locus tests

For the difference u = φ − f of the unnormalized potentials we compute
the derivative of η(f) ψ(u) along ∇u. A second product rule isolates the
term from differentiating a smooth cutoff χ in Xu–Zhang §4.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

theorem gradientPair_sub_left (hw : IsPositiveForm w) (p q r : FunR) (x : X) :
    hw.gradientPair (p - q) r x = hw.gradientPair p r x - hw.gradientPair q r x := by
  let e := achart V x
  have hx : x ∈ e.val.source := mem_chart_source _ _
  have hz := e.val.map_source hx
  have he : (p - q) ∘ e.val.symm = (p ∘ e.val.symm) - (q ∘ e.val.symm) := rfl
  change fderiv ℝ ((p - q) ∘ e.val.symm) (e.val x) (hw.chartGradient r e (e.val x)) = _
  rw [he, fderiv_sub ((smooth_in_chart p e hz).differentiableAt (by simp))
    ((smooth_in_chart q e hz).differentiableAt (by simp))]
  rfl

private theorem hasFDerivAt_test (p : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) :
    HasFDerivAt (fun y ↦ η (p (e.val.symm y)))
      (deriv η (p (e.val.symm z)) • fderiv ℝ (p ∘ e.val.symm) z) z :=
  ((hη.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
    ((smooth_in_chart p e hz).differentiableAt (by simp)).hasFDerivAt

/-- The test derivative is expressed using the mixed pairing of the
original potentials and their squared gradient lengths. -/
theorem fderiv_product_test (hw : IsPositiveForm w) (f φ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hψ : ContDiff ℝ 1 ψ) :
    let x := e.val.symm z
    fderiv ℝ ((fun y ↦ η (f y) * ψ (φ y - f y)) ∘ e.val.symm) z
        (hw.chartGradient (φ - f) e z) =
      deriv η (f x) * ψ (φ x - f x) * (hw.gradientPair φ f x - hw.gradientSq f x) +
      η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x := by
  intro x
  have h := (hasFDerivAt_test f e hz hη).mul (hasFDerivAt_test (φ - f) e hz hψ)
  change fderiv ℝ ((fun y ↦ η (f (e.val.symm y))) * fun y ↦ ψ ((φ - f) (e.val.symm y))) z
    (hw.chartGradient (φ - f) e z) = _
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [← hw.gradientPair_apply (φ - f) (φ - f) e hz,
    ← hw.gradientPair_apply f (φ - f) e hz, hw.gradientPair_self,
    hw.gradientPair_comm f (φ - f), hw.gradientPair_sub_left, hw.gradientPair_self]
  change η (f x) * (deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x) +
    ψ (φ x - f x) * (deriv η (f x) * (hw.gradientPair φ f x - hw.gradientSq f x)) = _
  ring

/-- Multiplying a test by a smooth cutoff adds the error term
η(f) ψ(u) dχ(∇u), with u = φ − f. -/
theorem fderiv_cutoff_test (hw : IsPositiveForm w) (f φ χ : FunR) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) {η ψ : ℝ → ℝ} (hη : ContDiff ℝ 1 η)
    (hψ : ContDiff ℝ 1 ψ) :
    let x := e.val.symm z
    fderiv ℝ ((fun y ↦ χ y * (η (f y) * ψ (φ y - f y))) ∘ e.val.symm) z
        (hw.chartGradient (φ - f) e z) =
      χ x * (deriv η (f x) * ψ (φ x - f x) *
        (hw.gradientPair φ f x - hw.gradientSq f x) +
        η (f x) * deriv ψ (φ x - f x) * hw.gradientSq (φ - f) x) +
      η (f x) * ψ (φ x - f x) * hw.gradientPair χ (φ - f) x := by
  intro x
  let T := (fun y ↦ η (f y) * ψ (φ y - f y)) ∘ e.val.symm
  have hT : DifferentiableAt ℝ T z :=
    ((hasFDerivAt_test f e hz hη).mul (hasFDerivAt_test (φ - f) e hz hψ)).differentiableAt
  change fderiv ℝ ((χ ∘ e.val.symm) * T) z (hw.chartGradient (φ - f) e z) = _
  rw [fderiv_mul ((smooth_in_chart χ e hz).differentiableAt (by simp)) hT]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  unfold T
  rw [hw.fderiv_product_test f φ e hz hη hψ, ← hw.gradientPair_apply χ (φ - f) e hz]
  rfl

end LeanGeometry.Kahler.IsPositiveForm
