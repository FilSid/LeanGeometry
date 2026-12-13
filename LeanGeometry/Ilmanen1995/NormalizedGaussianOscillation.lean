module

public import LeanGeometry.Ilmanen1995.GaussianAreaRatio
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! # Oscillation of signed tests controlled by the normalized defect -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- The fixed two-dimensional Gaussian used on the normalized flow. -/
@[expose] public noncomputable def fixedSurfaceGaussian {E : Type*}
    [NormedAddCommGroup E] (x : E) : ℝ :=
  backwardGaussian 2 0 x (-1)

public theorem fixedSurfaceGaussian_eq {E : Type*} [NormedAddCommGroup E] (x : E) :
    fixedSurfaceGaussian x = (4 * Real.pi)⁻¹ * Real.exp (-‖x‖ ^ 2 / 4) := by
  unfold fixedSurfaceGaussian backwardGaussian
  have h : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  rw [h,Real.rpow_neg_one]
  norm_num

public theorem fixedSurfaceGaussian_pos {E : Type*} [NormedAddCommGroup E] (x : E) :
    0 < fixedSurfaceGaussian x := by
  rw [fixedSurfaceGaussian_eq]
  positivity

/-- A signed compactly supported smooth test is exactly a Gaussian test
after division by the fixed weight. The nonzero denominator preserves
the support. -/
public theorem contDiff_support_div_fixedSurfaceGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : WithTop ℕ∞}
    {f : E → ℝ} (hf : ContDiff ℝ k f) :
    let ψ : E → ℝ := fun x ↦ f x / fixedSurfaceGaussian x
    ContDiff ℝ k ψ ∧ support ψ = support f ∧
      (∀ x, fixedSurfaceGaussian x * ψ x = f x) := by
  intro ψ
  have hρ : ContDiff ℝ k (fixedSurfaceGaussian : E → ℝ) := by
    rw [show (fixedSurfaceGaussian : E → ℝ) = _ from funext fixedSurfaceGaussian_eq]
    exact contDiff_const.mul (((contDiff_norm_sq ℝ (n := k)).neg.div_const 4).exp)
  refine ⟨hf.div hρ (fun x ↦ (fixedSurfaceGaussian_pos x).ne'),?_,?_⟩
  · ext x
    rw [mem_support,mem_support]
    change f x / fixedSurfaceGaussian x ≠ 0 ↔ f x ≠ 0
    exact ⟨fun h hf₀ ↦ h (by rw [hf₀,zero_div]),
      fun h ↦ div_ne_zero h (fixedSurfaceGaussian_pos x).ne'⟩
  · intro x
    dsimp [ψ]
    field_simp [(fixedSurfaceGaussian_pos x).ne']

/-- Cauchy–Schwarz with one factor constant on a finite restricted
space-time measure. -/
public theorem integral_norm_le_sqrt_mass_sq {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] {ν : Measure S} [IsFiniteMeasure ν]
    {Z : S → E} (hZ : AEStronglyMeasurable Z ν) (hE : Integrable (fun z ↦ ‖Z z‖ ^ 2) ν) :
    (∫ z, ‖Z z‖ ∂ν) ≤
      Real.sqrt (ν.real univ * (∫ z, ‖Z z‖ ^ 2 ∂ν)) := by
  have hz : MemLp (fun z ↦ ‖Z z‖) 2 ν := (memLp_two_iff_integrable_sq hZ.norm).mpr hE
  have hOne : MemLp (fun _ : S ↦ (1 : ℝ)) 2 ν := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (f := fun _ ↦ 1) (g := fun z ↦ ‖Z z‖)
    (.of_forall fun _ ↦ zero_le_one) (.of_forall fun _ ↦ norm_nonneg _) (by simpa using hOne)
    (by simpa using hz)
  have hExp : (1 / (2 : ℝ)) = 1 / 2 := rfl
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa only [one_mul,Real.one_rpow,integral_const,smul_eq_mul,mul_one,
    ← Real.rpow_natCast, Nat.cast_ofNat,hExp] using h

/-- The time variation of a compactly supported normalized test is
controlled by the mass and squared defect on its supporting cylinder.
This form applies to signed tests and to either ordering of the terms in
the first variation. -/
public theorem abs_integral_le_normalized_defect {S E : Type*} [MeasurableSpace S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Measure S} [IsFiniteMeasure ν]
    {Z : S → E} (hZ : AEStronglyMeasurable Z ν) (hE : Integrable (fun z ↦ ‖Z z‖ ^ 2) ν)
    {D : S → ℝ} {A B : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ᵐ z ∂ν, |D z| ≤ A * ‖Z z‖ + B * ‖Z z‖ ^ 2) :
    |∫ z, D z ∂ν| ≤ A * Real.sqrt (ν.real univ * (∫ z, ‖Z z‖ ^ 2 ∂ν)) +
      B * (∫ z, ‖Z z‖ ^ 2 ∂ν) := by
  have hZint : Integrable (fun z ↦ ‖Z z‖) ν :=
    ((memLp_two_iff_integrable_sq hZ.norm).mpr hE).integrable (by norm_num)
  calc
    _ ≤ ∫ z, A * ‖Z z‖ + B * ‖Z z‖ ^ 2 ∂ν := by
      have H := norm_integral_le_of_norm_le ((hZint.const_mul A).add (hE.const_mul B))
        (show ∀ᵐ z ∂ν, ‖D z‖ ≤ A * ‖Z z‖ + B * ‖Z z‖ ^ 2 by simpa only [Real.norm_eq_abs] using hBound)
      simpa only [Real.norm_eq_abs,Pi.add_apply] using H
    _ = A * (∫ z, ‖Z z‖ ∂ν) + B * (∫ z, ‖Z z‖ ^ 2 ∂ν) := by
      rw [integral_add (hZint.const_mul A) (hE.const_mul B),integral_const_mul,integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mass_sq hZ hE) hA) le_rfl

/-- Endpoint oscillation from the actual time derivative with respect to a
material area kernel. The derivative density is supported on the specified
cylinder and its first-order term is bounded by the defect norm. -/
public theorem abs_sub_le_of_deriv_integral_supported
    {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ : Kernel ℝ M) [IsSFiniteKernel κ] {a b : ℝ} (hab : a ≤ b)
    (K : Set (ℝ × M)) (hK : MeasurableSet K) (obs : ℝ → ℝ)
    (hCont : ContinuousOn obs (Icc a b)) (q : ℝ × M → ℝ) (hq : Measurable q)
    (hSupp : ∀ x ∉ K, q x = 0)
    (hDeriv : ∀ t ∈ Ioo a b, HasDerivAt obs (∫ x, q (t,x) ∂(κ t)) t)
    (Z : ℝ × M → E) (hZ : StronglyMeasurable Z) {A B : ℝ} (hA : 0 ≤ A)
    (hBound : ∀ z ∈ K, |q z| ≤ A * ‖Z z‖ + B * ‖Z z‖ ^ 2) :
    let μ := (volume.restrict (Ioc a b)) ⊗ₘ κ
    let ν := μ.restrict K
    μ K < (⊤ : ℝ≥0∞) →
    (∫⁻ z, ENNReal.ofReal (‖Z z‖ ^ 2) ∂ν) < (⊤ : ℝ≥0∞) →
    |obs b - obs a| ≤ A * Real.sqrt (ν.real univ * (∫ z, ‖Z z‖ ^ 2 ∂ν)) +
      B * (∫ z, ‖Z z‖ ^ 2 ∂ν) := by
  intro μ ν hMass hEnergy
  let : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hMass⟩
  have hZn : AEStronglyMeasurable Z ν := hZ.aestronglyMeasurable
  have hSq : Integrable (fun z ↦ ‖Z z‖ ^ 2) ν := by
    refine ⟨(hZn.norm.pow 2),?_⟩
    simpa only [hasFiniteIntegral_iff_norm, Real.norm_of_nonneg (sq_nonneg _)] using hEnergy
  have hNorm : Integrable (fun z ↦ ‖Z z‖) ν :=
    ((memLp_two_iff_integrable_sq hZn.norm).mpr hSq).integrable (by norm_num)
  have hDom : ∀ᵐ z ∂ν, |q z| ≤ A * ‖Z z‖ + B * ‖Z z‖ ^ 2 :=
    (ae_restrict_mem hK).mono hBound
  have hqν : Integrable q ν := by
    apply ((hNorm.const_mul A).add (hSq.const_mul B)).mono' hq.aestronglyMeasurable
    simpa only [Real.norm_eq_abs,Pi.add_apply] using hDom
  have hqμ : Integrable q μ := IntegrableOn.integrable_of_forall_notMem_eq_zero hqν hSupp
  have hint : IntervalIntegrable (fun t ↦ ∫ x, q (t,x) ∂(κ t)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    have h := (Measure.integrable_compProd_iff hqμ.aestronglyMeasurable).mp hqμ
    exact h.2.mono (hq.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
        exact norm_integral_le_integral_norm _)
  calc
    |obs b - obs a| = |∫ z, q z ∂ν| := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hCont hDeriv hint,
        intervalIntegral.integral_of_le hab, ← Measure.integral_compProd hqμ]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSupp]
    _ ≤ _ := abs_integral_le_normalized_defect hZn hSq hA hDom

end LeanGeometry.Ilmanen1995
