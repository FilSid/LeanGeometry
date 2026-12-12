module

public import LeanGeometry.GMT.QValued.DLSBlendProfiles
public import LeanGeometry.GMT.QValued.DLSBlend
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointwise gradient estimate for annular interpolation
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Metric
open scoped ContDiff

variable {m N : ℕ} {a R t : ℝ}
local notation "X" => Source m
local notation "Y" => Source N

private theorem four_sq (w x y z : Y) :
    ‖w + x + y + z‖^2 ≤ 4 * (‖w‖^2 + ‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have he : ‖w+x+y+z‖ ≤ ‖w‖+‖x‖+‖y‖+‖z‖ := by
    linarith [norm_add_le w x,norm_add_le (w+x) y,norm_add_le (w+x+y) z]
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  nlinarith [sq_nonneg (‖w‖-‖x‖),sq_nonneg (‖y‖-‖z‖),sq_nonneg (‖w‖+‖x‖-(‖y‖+‖z‖))]

private theorem tangential_bound {A D F : ℝ} {v : Y} (ht : 0 < t)
    (ha : t^(m-1)*(A/t)^2 ≤ D) (hv : ‖v‖ ≤ t⁻¹ * F) :
    t^(m-1)*‖A • v‖^2 ≤ D * F^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  calc
    _ ≤ t^(m-1) * (A^2 * (t⁻¹*F)^2) := by gcongr
    _ = t^(m-1)*(A/t)^2 * F^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private theorem normal_bound {A d D F : ℝ} {v : Y} (ht : 0 < t) (hd : |d| ≤ 1)
    (ha : t^(m-1)*A^2 ≤ D) (hv : ‖v‖ ≤ F) :
    t^(m-1)*‖(A*d) • v‖^2 ≤ D * F^2 := by
  have hd' : d^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
  calc
    _ ≤ t^(m-1) * (A^2 * 1 * F^2) := by gcongr
    _ = t^(m-1)*A^2 * F^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private theorem blend_four_bound (hm : 2 ≤ m) (ha : 0 < a) (ht : t ∈ Ioo a R)
    {d F G L M : ℝ} (hd : |d| ≤ 1) {v w y z : Y}
    (hv : ‖v‖ ≤ t⁻¹ * F) (hw : ‖w‖ ≤ t⁻¹ * G) (hy : ‖y‖ ≤ L) (hz : ‖z‖ ≤ M) :
    let A := dlsInnerWeight m a R t
    let B := dlsOuterWeight a R t
    let D := -(a/t)^m / (R-a) - m * (A/t)
    t^(m-1) * ‖A • v + B • w + (D*d) • y + ((D+1/(R-a))*d) • z‖^2 ≤
      16 * (m:ℝ)^2 * dlsShellWeight a R t *
        (a^(m-2)*F^2 + R^(m-2)*(G^2 + (R/(R-a))^2*L^2 + M^2)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dls_blend_profile_bounds hm ha ht
  have ht₀ := ha.trans ht.1
  have hR := ht₀.trans ht.2
  have hκ : 0 ≤ dlsShellWeight a R t := by unfold dlsShellWeight; positivity
  have hmul : 1 ≤ 4 * (m:ℝ)^2 := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have h₁' := (tangential_bound ht₀ h₁ hv).trans
    (le_mul_of_one_le_left (by positivity) hmul)
  have h₂' := (tangential_bound ht₀ h₂ hw).trans
    (le_mul_of_one_le_left (by positivity) hmul)
  have h₃' := normal_bound ht₀ hd h₃ hy
  have h₄' := normal_bound ht₀ hd h₄ hz
  refine (mul_le_mul_of_nonneg_left (four_sq _ _ _ _) (by positivity : 0 ≤ t^(m-1))).trans ?_
  linarith only [h₁',h₂',h₃',h₄']

/-- Smoothness of distance on the punctured space, in all orders. -/
theorem dls_dist_contDiff (x : X) :
    ContDiffOn ℝ ∞ (fun y => dist y x) {y | 0 < dist y x} := by
  simp only [dist_eq_norm]
  exact (contDiffOn_id.sub contDiffOn_const).norm ℝ
    (fun _ hy => norm_pos_iff.mp hy)

/-- Pointwise estimate for the j-th derivative. The quantities F,G are
angular upper bounds, while L,M bound the separation of the data and the
distance from the outer datum to the selected center. -/
theorem dls_blend_gradient_estimate (hm : 2 ≤ m) (ha : 0 < a) (x y : X)
    (ht : dist y x ∈ Ioo a R) (c : Y) (j : Fin m)
    {u v : X → Y} {G H : Fin m → X → Y} {F B L M : ℝ}
    (hG : ‖G j y‖ ≤ (dist y x)⁻¹ * F) (hH : ‖H j y‖ ≤ (dist y x)⁻¹ * B)
    (hu : ‖u y - v y‖ ≤ L) (hv : ‖v y - c‖ ≤ M) :
    (dist y x)^(m-1) * ‖dlsBlendGradient c
      (dlsInnerWeight m a R ∘ (dist · x)) (dlsOuterWeight a R ∘ (dist · x)) u v G H j y‖^2 ≤
      16 * (m:ℝ)^2 * dlsShellWeight a R (dist y x) *
        (a^(m-2)*F^2 + R^(m-2)*(B^2 + (R/(R-a))^2*L^2 + M^2)) := by
  let d : X → ℝ := (dist · x)
  let e : X := EuclideanSpace.single j 1
  have ht₀ := ha.trans ht.1
  have h₁ : DifferentiableAt ℝ d y :=
    ((dls_dist_contDiff x).contDiffAt
      ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds ht₀)).differentiableAt
        (by simp)
  have h₂ : |fderiv ℝ d y e| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    have he : ‖e‖ = 1 := by simp [e]
    refine ((fderiv ℝ d y).le_opNorm _).trans ?_
    rw [he,mul_one]
    have hd : LipschitzWith 1 d := LipschitzWith.of_dist_le_mul fun z w => by
      simpa only [NNReal.coe_one,one_mul] using dist_dist_dist_le_left z w x
    exact norm_fderiv_le_of_lipschitz ℝ hd
  have hA := ((dls_innerWeight_deriv hm a R ht₀).comp_hasFDerivAt y h₁.hasFDerivAt).fderiv
  have hB := ((dls_outerWeight_deriv a R (dist y x)).comp_hasFDerivAt y h₁.hasFDerivAt).fderiv
  unfold dlsBlendGradient
  rw [hA,hB]
  simp only [smul_apply,smul_eq_mul,← add_mul,Function.comp_apply]
  exact blend_four_bound hm ha ht h₂ hG hH hu hv

end LeanGeometry.QValued
