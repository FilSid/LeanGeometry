module

public import LeanGeometry.Geometry.Complex.ChartMaximum
public import LeanGeometry.Analysis.PDE.ParabolicComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform stability for the linearized potential equation (3.10)

Only two spatial derivatives in the preferred chart, continuity on the
closed cylinder, and left time derivatives at positive times are needed.
There is no uniform ellipticity constant in this zeroth-order estimate.
-/

public section
namespace KAWA
open Filter Set Matrix
open scoped Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [CompactSpace X] {T M C : ℝ} {f h : X × ℝ → ℝ}
  {A : X × ℝ → Matrix (Fin n) (Fin n) ℂ}

local notation "V" => (Fin n → ℂ)
local notation "slice(" u "," t ")" => (fun y ↦ u (y,t))

private theorem linear_heat_upper
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, f (x,0) ≤ M)
    (hh : ∀ t ∈ Ioc 0 T, ∀ x, h (x,t) ≤ C)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, (A (x,t)).PosDef)
    (hs : ∀ t ∈ Ioc 0 T, ∀ x, ContDiffAt ℝ 2
      (slice(f,t) ∘ (chartAt V x).symm) (chartAt V x x))
    (he : ∀ t (ht : t ∈ Ioc 0 T), ∀ x, HasDerivWithinAt (fun r ↦ f (x,r))
      (((A (x,t))⁻¹ * chartHessian (Fin n) slice(f,t) x (hs t ht x)).trace.re + h (x,t))
      (Iio t) t) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f (x,t) ≤ M + C * t := by
  let g := fun p : X × ℝ ↦ f p - C * p.2
  have hg : ContinuousOn g (univ ×ˢ Icc 0 T) :=
    hc.sub (continuous_const.mul continuous_snd).continuousOn
  have hz (y : X) : g (y,0) ≤ M := by simpa only [g,mul_zero,sub_zero] using h₀ y
  apply sub_le_iff_le_add.mp
  refine parabolic_maximum hg hz ?_ x ht
  intro r hr y hm
  have hy : IsLocalMax slice(f,r) y :=
    Eventually.of_forall fun z ↦ (sub_le_sub_iff_right (C*r)).mp (hm z)
  have hu := (Complex.nonpos_iff.mp
    (trace_inv_mul_nonpos (chartHessian_nonpos (hs r hr y) hy) (hp r hr y))).1
  have hd : HasDerivWithinAt (fun u ↦ C * u) C (Iio r) r := by
    simpa only [mul_one] using
      ((hasDerivAt_id' r).const_mul C).hasDerivWithinAt (s := Iio r)
  exact ⟨_, (he r hr y).sub hd, sub_nonpos.mpr (add_le_of_nonpos_of_le hu (hh r hr y))⟩

/-- The solution of (3.10) satisfies the sharp sup-norm bound through
the final time. In particular the homogeneous zero-data kernel vanishes.
The time-dependent coefficient is any positive definite Hermitian
matrix in the preferred chart. -/
theorem linear_heat_abs_le
    (hc : ContinuousOn f (univ ×ˢ Icc 0 T)) (h₀ : ∀ x, |f (x,0)| ≤ M)
    (hh : ∀ t ∈ Ioc 0 T, ∀ x, |h (x,t)| ≤ C)
    (hp : ∀ t ∈ Ioc 0 T, ∀ x, (A (x,t)).PosDef)
    (hs : ∀ t ∈ Ioc 0 T, ∀ x, ContDiffAt ℝ 2
      (slice(f,t) ∘ (chartAt V x).symm) (chartAt V x x))
    (he : ∀ t (ht : t ∈ Ioc 0 T), ∀ x, HasDerivWithinAt (fun r ↦ f (x,r))
      (((A (x,t))⁻¹ * chartHessian (Fin n) slice(f,t) x (hs t ht x)).trace.re + h (x,t))
      (Iio t) t) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f (x,t)| ≤ M + C * t := by
  refine abs_le.mpr ⟨?_,linear_heat_upper hc (fun y ↦ (abs_le.mp (h₀ y)).2)
    (fun r hr y ↦ (abs_le.mp (hh r hr y)).2) hp hs he x ht⟩
  have hs' : ∀ t ∈ Ioc 0 T, ∀ y, ContDiffAt ℝ 2
      (slice((-f),t) ∘ (chartAt V y).symm) (chartAt V y y) :=
    fun r hr y ↦ (hs r hr y).neg
  apply neg_le.mp
  refine linear_heat_upper (h := -h) hc.neg (fun y ↦ neg_le.mp (abs_le.mp (h₀ y)).1)
    (fun r hr y ↦ neg_le.mp (abs_le.mp (hh r hr y)).1) hp hs' ?_ x ht
  intro r hr y
  have hneg : chartHessian (Fin n) slice((-f),r) y (hs' r hr y) =
      -chartHessian (Fin n) slice(f,r) y (hs r hr y) := by
    have hl (B : V →L[ℝ] V →L[ℝ] ℝ) : leviMatrix (-B) = -leviMatrix B := by
      ext i j
      apply Complex.ext <;> simp only [leviMatrix, Matrix.neg_apply, of_apply, leviValue,
        _root_.neg_apply, Complex.neg_re, Complex.neg_im] <;> ring
    let F := slice(f,r) ∘ (chartAt V y).symm
    have hF : fderiv ℝ (-F) = -fderiv ℝ F := funext fun _ ↦ fderiv_neg
    change leviMatrix (fderiv ℝ (fderiv ℝ (-F)) (chartAt V y y)) =
      -leviMatrix (fderiv ℝ (fderiv ℝ F) (chartAt V y y))
    rw [hF, fderiv_neg, hl]
  rw [hneg,Matrix.mul_neg,trace_neg,Complex.neg_re,Pi.neg_apply,← neg_add]
  exact (he r hr y).neg

end KAWA
