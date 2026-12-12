module

public import LeanGeometry.GMT.QValued.DLSCylinderLift
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import LeanGeometry.GMT.QValued.DLSChartMean

/-!
# Axial averaging for cylindrical maps

The same fixed, nonnegative smooth probability density in the interval
(0,1) is used for all scalar probes. This gives a common derivative bound
on the base without choosing a slice separately for each probe.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open TopologicalSpace MeasureTheory Filter Metric Set Topology Bornology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {U : Opens (Source m)}
local notation "X" => Source m
local notation "Y" => Source (m+1)
local notation "Z" => Sym (Source n) Q
local notation "μ" => volume.restrict (U : Set X)
local notation "ν" => volume.restrict (Ioo (0:ℝ) 1)
local notation "P" => ℝ × X
local notation "C" => (dlsCylCons (m:=m))
local notation "V" => dlsCylinder 0 1 U
local notation "λV" => volume.restrict (dlsCylinder 0 1 U : Set Y)

private def cylBump : ContDiffBump (1/2:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def dlsCylWeight := cylBump.normed volume

theorem dlsCylWeight_smooth : ContDiff ℝ ∞ dlsCylWeight :=
  cylBump.contDiff_normed

theorem dlsCylWeight_support : tsupport dlsCylWeight ⊆ Ioo (0:ℝ) 1 := by
  rw [dlsCylWeight,ContDiffBump.tsupport_normed_eq]
  intro t ht
  change dist t (1/2:ℝ) ≤ 1/4 at ht
  rw [Real.dist_eq,abs_le] at ht
  constructor <;> linarith

theorem dlsCylWeight_compact : HasCompactSupport dlsCylWeight :=
  cylBump.hasCompactSupport_normed

theorem dlsCylWeight_integral : (∫ t in Ioo (0:ℝ) 1, dlsCylWeight t) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by by_contra h; exact ht (dlsCylWeight_support (subset_tsupport _ h)))]
  exact cylBump.integral_normed

/-- Averaging a real function along one unit interval in the axial direction. -/
@[expose] def dlsCylAverage (v : Y → ℝ) (x : X) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, v (C (t,x)) * dlsCylWeight t

@[simp] theorem dlsCylAverage_lift (f : X → ℝ) : dlsCylAverage (dlsCylLift f) = f := by
  funext x
  simp only [dlsCylAverage,dlsCylLift_cons,integral_const_mul,dlsCylWeight_integral,mul_one]

variable {v w : Source (m+1) → ℝ}

theorem dlsCylAverage_product (hv : MemLp v 2 λV) :
    MemLp (fun p : P => v (C p) * dlsCylWeight p.1) 2 ((ν).prod μ) := by
  have hh := hv.comp_measurePreserving dlsCylCons_mp
  have hw := dlsCylWeight_smooth.continuous
  obtain ⟨M,hM⟩ := dlsCylWeight_compact.exists_bound_of_continuous hw
  refine (hh.norm.const_mul M).mono' (hh.aestronglyMeasurable.mul
    (hw.comp continuous_fst).aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hM p.1) (norm_nonneg _)

theorem dlsCylAverage_memLp (hU : IsBounded (U : Set X)) (hv : MemLp v 2 λV) :
    MemLp (dlsCylAverage v) 2 μ := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let : IsProbabilityMeasure ν := ⟨by simp [Real.volume_Ioo]⟩
  have h := dlsCylAverage_product hv
  have hi := h.integrable one_le_two
  apply (memLp_two_iff_integrable_sq hi.integral_prod_right.aestronglyMeasurable).mpr
  apply h.integrable_sq.integral_prod_right.mono'
    (hi.integral_prod_right.aestronglyMeasurable.pow 2)
  filter_upwards [hi.prod_left_ae,h.integrable_sq.prod_left_ae] with x hx hx'
  rw [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  exact (even_two.convexOn_pow (𝕜:=ℝ)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hx hx'

theorem dlsCylAverage_le (hU : IsBounded (U : Set X))
    (hv : MemLp v 2 λV) (hw : MemLp w 2 λV) (h : ∀ᵐ y ∂λV, |v y| ≤ w y) :
    ∀ᵐ x ∂μ, |dlsCylAverage v x| ≤ dlsCylAverage w x := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have h₁ := (dlsCylAverage_product hv).integrable one_le_two
  have h₂ := (dlsCylAverage_product hw).integrable one_le_two
  have h₃ : ∀ᵐ p : P ∂(ν).prod μ, |v (C p)| ≤ w (C p) :=
    dlsCylCons_mp.quasiMeasurePreserving.ae h
  have h₄ : ∀ᵐ p : X × ℝ ∂(μ).prod ν, |v (C p.swap)| ≤ w (C p.swap) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h₃
  filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae,Measure.ae_ae_of_ae_prod h₄] with x hx hy hxy
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hx.norm hy ?_)
  filter_upwards [hxy] with t ht
  have hp : 0 ≤ dlsCylWeight t := cylBump.nonneg_normed t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right ht hp

end LeanGeometry.QValued
