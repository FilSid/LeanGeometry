module

public import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

/-! # Bounding a holomorphic differential by its real component energies -/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Matrix
open scoped Manifold ContDiff ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem chartDerivative_sq_le (hw : IsPositiveForm w) (p : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (r : V) :
    fderiv ℝ (p ∘ e.val.symm) z r ^ 2 ≤ hw.gradientSq p (e.val.symm z) * w.val e z ![r, I • r] := by
  have h := hw.chartPairing_sq_le e hz (hw.chartGradient p e z) r
  rwa [hw.chartGradient_pairing p e hz, ← hw.gradientSq_apply p e hz] at h

/-- The real and imaginary Dirichlet energy densities bound the squared
holomorphic differential in the Hermitian metric. The real metric
pairing contributes the factor of two. -/
theorem IsPositiveForm.norm_sq_fderiv_le_of_components (hw : IsPositiveForm w)
    (h : X → ℂ) (u v : FunR) (hu : ∀ x, u x = (h x).re) (hv : ∀ x, v x = (h x).im)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hd : DifferentiableAt ℂ (h ∘ e.val.symm) z) (r : V) :
    ‖fderiv ℂ (h ∘ e.val.symm) z r‖ ^ 2 ≤
      2 * (hw.gradientSq u (e.val.symm z) + hw.gradientSq v (e.val.symm z)) *
        (star r ⬝ᵥ (metricMatrix w e z *ᵥ r)).re := by
  have hDr := (Complex.reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)).fderiv
  have hDi := (Complex.imCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)).fderiv
  have hRe : fderiv ℝ (u ∘ e.val.symm) z r = (fderiv ℂ (h ∘ e.val.symm) z r).re := by
    rw [show u ∘ e.val.symm = Complex.reCLM ∘ (h ∘ e.val.symm) from
      funext fun y ↦ hu (e.val.symm y), hDr]
    rfl
  have hIm : fderiv ℝ (v ∘ e.val.symm) z r = (fderiv ℂ (h ∘ e.val.symm) z r).im := by
    rw [show v ∘ e.val.symm = Complex.imCLM ∘ (h ∘ e.val.symm) from
      funext fun y ↦ hv (e.val.symm y), hDi]
    rfl
  rw [Complex.sq_norm, Complex.normSq_apply, ← hRe, ← hIm, ← pow_two, ← pow_two]
  calc
    _ ≤ hw.gradientSq u (e.val.symm z) * w.val e z ![r, I • r] +
        hw.gradientSq v (e.val.symm z) * w.val e z ![r, I • r] :=
      add_le_add (chartDerivative_sq_le hw u e hz r) (chartDerivative_sq_le hw v e hz r)
    _ = _ := by
      rw [metricMatrix_eval w e hz, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, I_mul_im]
      ring

end LeanGeometry.Kahler
