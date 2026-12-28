module

public import LeanGeometry.Geometry.Kahler.GradientPairing
public import LeanGeometry.Geometry.Kahler.ConePositivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Logarithmic derivative of a homogeneous family

The weights are real and may be unequal. The derivative of the log
of the squared norm is a convex combination of twice these weights.
The bound does not depend on a lower bound for the norm.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Real
open scoped Manifold ContDiff

variable {ι : Type*} [Fintype ι]

private theorem derivative_at_zero (α m : ι → ℝ) (hp : 0 < ∑ i, m i) :
    HasDerivAt (fun t : ℝ ↦ log (∑ i, exp (α i * t) ^ 2 * m i))
      ((∑ i, 2 * α i * m i) / (∑ i, m i)) 0 := by
  have hd (i : ι) : HasDerivAt (fun t : ℝ ↦ exp (α i * t) ^ 2 * m i) (2 * α i * m i) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_mul (α i)).exp.pow 2).mul_const (m i)) using 1
    simp
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)
  simpa only [mul_zero, exp_zero, one_pow, one_mul] using h.log (by simpa using hp.ne')

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Quantitative bound on the drift term from the actual action on
the defining functions. No rationality of the weights is needed. -/
theorem abs_gradientPair_log_le (hw : IsPositiveForm w) (f ℓ : FunR)
    (Φ : Flow ℝ X) (hflow : ∀ x t (e : Chart n X), Φ t x ∈ e.val.source →
      HasDerivAt (fun s ↦ e.val (Φ s x)) (hw.chartGradient f e (e.val (Φ t x))) t)
    (h : X → ι → ℂ) (α : ι → ℝ) (hp : ∀ x, 0 < ∑ i, ‖h x i‖ ^ 2)
    (hl : ∀ x, ℓ x = log (∑ i, ‖h x i‖ ^ 2))
    (hs : ∀ x t i, h (Φ t x) i = (exp (α i * t) : ℂ) * h x i)
    (x : X) : |hw.gradientPair f ℓ x| ≤ ∑ i, |2 * α i| := by
  let m (i : ι) := ‖h x i‖ ^ 2
  have hm : 0 < ∑ i, m i := hp x
  have ht := hw.hasDerivAt_gradient_flow Φ hflow ℓ (hw.gradientPair ℓ f)
    (fun e _ hz ↦ (hw.gradientPair_apply ℓ f e hz).symm) x 0
  have he : (fun t ↦ ℓ (Φ t x)) = fun t ↦ log (∑ i, exp (α i * t) ^ 2 * m i) := by
    funext t
    simp only [hl, hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), m]
  rw [he, Φ.map_zero_apply] at ht
  rw [hw.gradientPair_comm, ht.unique (derivative_at_zero α m hm), abs_div,
    abs_of_pos hm, div_le_iff₀ hm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : 0 ≤ m i := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j ↦ |2 * α j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) hi

end LeanGeometry.Kahler.IsPositiveForm
