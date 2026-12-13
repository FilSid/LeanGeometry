module

public import LeanGeometry.Ilmanen1995.NormalizedGaussianOscillation
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Compact signed tests on normalized material flows -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Huisken1990 MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Constants for a fixed compact test are independent of the material
flow. Its signed normalized first variation is controlled by the
area and squared residual on the material preimage of one fixed open ball. -/
public theorem exists_fixedGaussian_test_oscillation_control
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfS : HasCompactSupport f) :
    ∃ (ψ : E → ℝ) (A B R : ℝ), 0 ≤ A ∧ 0 ≤ B ∧ 0 < R ∧
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∀ x, fixedSurfaceGaussian x * ψ x = f x) ∧
      ∀ (κ : Kernel ℝ M) [IsSFiniteKernel κ] (X Z : ℝ × M → E) (_hX : Measurable X)
        (_hZ : Measurable Z) (a b : ℝ), a ≤ b →
        (let obs (t : ℝ) := ∫ x, f (X (t,x)) ∂(κ t)
         let q (z : ℝ × M) := fixedSurfaceGaussian (X z) *
           (⟪gradient ψ (X z),Z z⟫_ℝ - ψ (X z) * ‖Z z‖ ^ 2)
         let K := X ⁻¹' Metric.ball (0 : E) R
         let μ := (volume.restrict (Ioc a b)) ⊗ₘ κ
         let ν := μ.restrict K
         ContinuousOn obs (Icc a b) →
         (∀ t ∈ Ioo a b, HasDerivAt obs (∫ x, q (t,x) ∂(κ t)) t) →
         μ K < (⊤ : ℝ≥0∞) →
         (∫⁻ z, ENNReal.ofReal (‖Z z‖ ^ 2) ∂ν) < (⊤ : ℝ≥0∞) →
         |obs b - obs a| ≤ A * Real.sqrt
           (ν.real univ * (∫⁻ z, ENNReal.ofReal (‖Z z‖ ^ 2) ∂ν).toReal) +
             B * (∫⁻ z, ENNReal.ofReal (‖Z z‖ ^ 2) ∂ν).toReal) := by
  let ψ (x : E) := f x / fixedSurfaceGaussian x
  obtain ⟨hψ,hSupp,hOne⟩ := contDiff_support_div_fixedSurfaceGaussian hf
  have hts : tsupport ψ = tsupport f := congrArg closure hSupp
  have hψS : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hts]
    exact hfS
  obtain ⟨R₀,hR₀⟩ := hψS.isBounded.subset_ball (0 : E)
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hIn : tsupport ψ ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_right _ _))
  have hgrad : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hψ.continuous_fderiv (by norm_num))
  have hρ : Continuous (fixedSurfaceGaussian : E → ℝ) := by
    rw [show (fixedSurfaceGaussian : E → ℝ) = _ from funext fixedSurfaceGaussian_eq]
    fun_prop
  have hAcont : Continuous (fun x : E ↦ fixedSurfaceGaussian x * ‖gradient ψ x‖) :=
    hρ.mul hgrad.norm
  have hBcont : Continuous (fun x : E ↦ fixedSurfaceGaussian x * |ψ x|) :=
    hρ.mul hψ.continuous.abs
  obtain ⟨A₀,hA₀⟩ := Bornology.IsBounded.exists_norm_le
    ((isCompact_closedBall (0 : E) R).image hAcont).isBounded
  obtain ⟨B₀,hB₀⟩ := Bornology.IsBounded.exists_norm_le
    ((isCompact_closedBall (0 : E) R).image hBcont).isBounded
  refine ⟨ψ,max 0 A₀,max 0 B₀,R,le_max_left _ _,le_max_left _ _,hR,hψ,hψS,hOne,?_⟩
  intro κ _ X Z hX hZ a b hab obs q K μ ν hCont hDer hMass hFin
  have hq : Measurable q := ((hρ.measurable.comp hX).mul
    (((hgrad.measurable.comp hX).inner hZ).sub
      ((hψ.continuous.measurable.comp hX).mul (hZ.norm.pow_const 2))))
  have hZero (z : ℝ × M) (hz : z ∉ K) : q z = 0 := by
    have hn : X z ∉ tsupport ψ := fun h ↦ hz (hIn h)
    have hψ₀ := image_eq_zero_of_notMem_tsupport hn
    have hg₀ : gradient ψ (X z) = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hn, map_zero]
    simp only [q,hψ₀,hg₀,inner_zero_left,zero_mul,sub_zero,mul_zero]
  have hDom (z : ℝ × M) (hz : z ∈ K) :
      |q z| ≤ max 0 A₀ * ‖Z z‖ + max 0 B₀ * ‖Z z‖ ^ 2 := by
    let x := X z
    have hball : x ∈ Metric.closedBall 0 R := Metric.ball_subset_closedBall hz
    have hρ₀ := (fixedSurfaceGaussian_pos x).le
    have hA' : fixedSurfaceGaussian x * ‖gradient ψ x‖ ≤ max 0 A₀ :=
      (Real.le_norm_self _).trans ((hA₀ _ (mem_image_of_mem _ hball)).trans (le_max_right _ _))
    have hB' : fixedSurfaceGaussian x * |ψ x| ≤ max 0 B₀ :=
      (Real.le_norm_self _).trans ((hB₀ _ (mem_image_of_mem _ hball)).trans (le_max_right _ _))
    calc
      |q z| ≤ fixedSurfaceGaussian x *
          (‖gradient ψ x‖ * ‖Z z‖ + |ψ x| * ‖Z z‖ ^ 2) := by
        rw [show q z = _ from rfl,abs_mul,abs_of_nonneg hρ₀]
        apply mul_le_mul_of_nonneg_left _ hρ₀
        refine (abs_sub _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
        rw [abs_mul,abs_of_nonneg (sq_nonneg (‖Z z‖))]
      _ ≤ _ := by
        rw [mul_add,← mul_assoc,← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hB' (sq_nonneg _))
  have hOsc := abs_sub_le_of_deriv_integral_supported κ hab K (hX Metric.isOpen_ball.measurableSet)
    obs hCont q hq hZero hDer Z hZ.stronglyMeasurable (le_max_left 0 A₀) hDom hMass hFin
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hZ.norm.pow_const 2).aestronglyMeasurable] at hOsc
  exact hOsc

end LeanGeometry.Ilmanen1995
