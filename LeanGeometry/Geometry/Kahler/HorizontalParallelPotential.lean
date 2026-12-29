module

public import LeanGeometry.Geometry.Kahler.DriftBochnerGradient
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The potential in horizontal coordinates

Differentiating the energy identity shows that the gradient belongs to
the fixed space of the Hessian, even where it vanishes. Pairing its real
frame expansion with itself recovers the complex squared norm.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Express twice the potential as a sum of complex squared norms in any frame
giving the real expansion of vectors fixed by the covariant Hessian. -/
theorem IsPositiveForm.potential_eq_sum_norm_sq_of_frame (hw : IsPositiveForm w)
    (p : FunR) (hsq : ∀ x, hw.gradientSq p x = 2 * p x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (U : Fin d → E)
    (hex : ∀ v, chartRealCovDeriv w e (hw.chartRealGradient p e) y v = v →
      v = ∑ i, (chartRealMetric w e y v (U i) • U i +
        chartRealMetric w e y v (I • U i) • (I • U i)))
    (s r : Fin d → ℝ)
    (hs : ∀ i, s i = chartRealMetric w e y (hw.chartRealGradient p e y) (U i))
    (hr : ∀ i, r i = chartRealMetric w e y (hw.chartRealGradient p e y) (I • U i)) :
    2 * p (e.val.symm (S y)) = ∑ i, ‖(s i : ℂ) + I * (r i : ℂ)‖ ^ 2 := by
  let W := hw.chartRealGradient p e
  have hfix : chartRealCovDeriv w e W y (W y) = W y := by
    apply smul_right_injective E (two_ne_zero (α := ℝ))
    have h := hw.chartRealGradient_gradientSq p ((2 : ℝ) • p) (fun x ↦ (hsq x).symm) e hy
    refine h.symm.trans ?_
    apply (hw.chartRealMetric_invertible e hy).injective
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hp : ⇑((2 : ℝ) • p) ∘ e.val.symm ∘ S = (2 : ℝ) • (p ∘ e.val.symm ∘ S) := rfl
    rw [hw.chartRealGradient_pairing _ e hy, hp, fderiv_const_smul_field, map_smul,
      Pi.smul_apply, _root_.smul_apply, _root_.smul_apply, hw.chartRealGradient_pairing p e hy]
  rw [← hsq, hw.gradientSq_eq_chartRealMetric p e hy]
  refine (congrArg (chartRealMetric w e y (W y)) (hex (W y) hfix)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, ← normSq_eq_norm_sq, normSq_apply, add_re, add_im, I_mul_re,
    I_mul_im, ofReal_im, ofReal_im, ofReal_re, ofReal_re, neg_zero, add_zero, zero_add,
    smul_eq_mul, smul_eq_mul, hs, hr]

end LeanGeometry.Kahler
