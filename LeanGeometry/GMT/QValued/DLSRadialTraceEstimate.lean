module

public import LeanGeometry.GMT.QValued.DLSPolar
import LeanGeometry.GMT.QValued.DLSFlatSlices
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial estimate on the outer shell

The difference of two smooth spherical restrictions is bounded in L²
by the square root of the gap times the ambient gradient norm, uniformly
on the outer half of the ball.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Distributions Gradient
attribute [local instance] matchingMetric

variable {d : ℕ} {x : Source (d+1)} {r R : ℝ}
local notation "X" => Source (d+1)
local notation "S" => (sphere (0:X) 1 : Type)
local notation "σ" => Measure.toSphere (volume : Measure X)
local notation "V" => (Opens.mk (ball x R) isOpen_ball)
local notation "μB" => volume.restrict (ball x R)
variable {φ : Source (d+1) → ℝ}

private theorem line_bound (hr : r ≤ R) {B : ℝ → ℝ} (hB : Continuous B)
    (hn : ∀ s, 0 ≤ B s) :
    (∫ s in Ioo r R, B s) ≤ Real.sqrt (R-r) * Real.sqrt (∫ s in Ioo r R, (B s)^2) := by
  have hs : MemLp B (ENNReal.ofReal 2) (volume.restrict (Ioc r R)) :=
    by
      rw [show ENNReal.ofReal 2 = 2 by simp,memLp_two_iff_integrable_sq hB.aestronglyMeasurable]
      exact (hB.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ : ℝ => (1:ℝ)) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall hn) (memLp_const _) hs
  simpa only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,setIntegral_const,
    smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le hr,integral_Ioc_eq_integral_Ioo] using h

private theorem line_estimate (x : X) (hφ : ContDiff ℝ 1 φ) (hr : r ≤ R) (θ : S) :
    (φ (x + R • θ.val) - φ (x + r • θ.val))^2 ≤ (R-r) *
      (∫ t in Ioo r R, ‖∇ φ (x + t • θ.val)‖^2) := by
  let γ (t : ℝ) := x + t • θ.val
  let B (t : ℝ) := ‖∇ φ (γ t)‖
  let D (t : ℝ) := ⟪∇ φ (γ t),θ.val⟫
  have hγ : Continuous γ := by unfold γ; fun_prop
  have hc : Continuous (fun t => ∇ φ (γ t)) :=
    (hφ.gradient_right (m:=0) (by simp)).continuous.comp hγ
  have hd (t : ℝ) : HasDerivAt (φ ∘ γ) (D t) t := by
    have hγ' : HasDerivAt γ θ.val t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const θ.val).const_add x
    rw [show D t = fderiv ℝ φ (γ t) θ.val from inner_gradient_left]
    exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hγ'
  have hi : Continuous D := hc.inner continuous_const
  have he : (∫ t in Ioo r R, D t) = φ (x + R • θ.val) - φ (x + r • θ.val) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
    rfl
  have hh : ‖∫ t in Ioo r R, D t‖ ≤ ∫ t in Ioo r R, B t :=
    norm_integral_le_of_norm_le (hc.norm.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (.of_forall fun t => (norm_inner_le_norm (∇ φ (γ t)) θ.val).trans_eq (by simp [B]))
  rw [← he,← sq_abs,← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hh.trans (line_bound hr hc.norm (fun _ => norm_nonneg _))) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hr),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem polar_integrable {F : X → ℝ} (x : X) (r R : ℝ) (hc : Continuous F) :
    Integrable (fun z : ℝ × S => F (x + z.1 • z.2.val)) ((volume.restrict (Ioo r R)).prod σ) := by
  have ht : Continuous (fun z : ℝ × S => F (x + z.1 • z.2.val)) := by fun_prop
  have hi : IntegrableOn (fun z : ℝ × S => F (x + z.1 • z.2.val)) (Icc r R ×ˢ univ)
      ((volume : Measure ℝ).prod σ) := ht.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)
  have hi' := hi.mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rwa [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi'

private theorem shell_bound {F : X → ℝ} (x : X) (hc : Continuous F) (hp : ∀ y, 0 ≤ F y)
    (hR : 0 < R) (hr : R/2 ≤ r) :
    (R/2)^d * (∫ t in Ioo r R, ∫ θ : S, F (x + t • θ.val) ∂σ) ≤ ∫ y in ball x R, F y := by
  have hi : IntegrableOn F (ball x R) := (hc.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hh := (polar_integrable x r R hc).integral_prod_left
  have hpos := (show 0 < R/2 by positivity).trans_le hr
  rw [dls_integral_ball_spheres hi,← integral_const_mul]
  have hI := (dls_integrable_spheres hi).2
  have hs : Ioo r R ⊆ Ioo 0 R := Ioo_subset_Ioo_left hpos.le
  refine le_trans ?_ (setIntegral_mono_set hI ?_ (Eventually.of_forall (fun _ h => hs h)))
  · apply integral_mono_ae (hh.const_mul _)
      (hI.mono_set hs)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hr.trans ht.1.le) _)
      (integral_nonneg fun _ => hp _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (pow_nonneg ht.1.le _) (integral_nonneg fun _ => hp _)


/-- An L² estimate for traces of smooth real functions. The constant
remains uniform as the inner radius tends to R. -/
theorem dls_radial_trace_estimate (x : X) (hφ : ContDiff ℝ 1 φ) (hR : 0 < R)
    (hr : R/2 ≤ r) (hr' : r ≤ R) :
    (∫ θ : S, (φ (x + R • θ.val) - φ (x + r • θ.val))^2 ∂σ) ≤
      (R-r) / (R/2)^d * ∫ y in ball x R, ‖∇ φ y‖^2 := by
  let F (y : X) := ‖∇ φ y‖^2
  have hc : Continuous F := (hφ.gradient_right (m:=0) (by simp)).continuous.norm.pow 2
  have hi := polar_integrable x r R hc
  have hh : Continuous (fun θ : S => (φ (x + R • θ.val) - φ (x + r • θ.val))^2) := by
    have ht := hφ.continuous
    fun_prop
  refine (integral_mono (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hi.integral_prod_right.const_mul (R-r)) (line_estimate x hφ hr')).trans ?_
  rw [integral_const_mul,← integral_integral_swap (f:=fun t (θ : S) => F (x + t • θ.val)) hi,
    div_mul_eq_mul_div,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr')
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact shell_bound x hc (fun _ => sq_nonneg _) hR hr

end LeanGeometry.QValued
