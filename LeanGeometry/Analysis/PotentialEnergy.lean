module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Potential energy from a positive-part test

Xu–Zhang §4 tests the drift of the potential f against (R − f)₊. The test
controls the energy on strict sublevels. The first two moments then give a
uniform bound, and monotone convergence yields global integrability.
-/

public section
namespace LeanGeometry
open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f G : X → ℝ} {n : ℝ}

/-- The centered first moment transfers the linear term to the tail. On
that tail, R ≤ f and n ≤ R allow us to absorb it into the second moment. -/
theorem setIntegral_energy_of_posPart_test
    (hm : Measurable f)
    (hmom : Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
      Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ)
    {R : ℝ} (hR : n ≤ R)
    (htest : (∫ x, max (R - f x) 0 * (2 * n - 2 * f x) ∂μ) =
      ∫ x in {x | f x < R}, G x ∂μ) :
    (∫ x in {x | f x < R}, G x ∂μ) =
      2 * R * (∫ x in {x | R ≤ f x}, f x - n ∂μ) +
      2 * (∫ x in {x | f x < R}, f x * (f x - n) ∂μ) ∧
    (∫ x in {x | f x < R}, G x ∂μ) ≤ 2 * (∫ x, f x * (f x - n) ∂μ) ∧
    2 * (∫ x, f x * (f x - n) ∂μ) ≤ 2 * n * μ.real univ := by
  obtain ⟨hf, hmean, hsq, hmoment⟩ := hmom
  let s := {x | f x < R}
  have hs : MeasurableSet s := measurableSet_lt hm measurable_const
  have hsc : {x | R ≤ f x} = sᶜ := by
    ext x
    exact (not_lt : ¬ f x < R ↔ R ≤ f x).symm
  have hd : Integrable (fun x ↦ f x - n) μ := hf.sub (integrable_const n)
  have hz : (∫ x in s, f x - n ∂μ) + (∫ x in sᶜ, f x - n ∂μ) = 0 := by
    rw [integral_add_compl hs hd, integral_sub hf (integrable_const n), integral_const,
      smul_eq_mul, hmean, mul_comm n, sub_self]
  have he (x : X) : f x * (f x - n) = f x ^ 2 - n * f x := by ring
  have hi : Integrable (fun x ↦ f x * (f x - n)) μ := by
    simp_rw [he]
    exact hsq.sub (hf.const_mul n)
  have ht : (∫ x in s, G x ∂μ) =
      2 * R * (∫ x in sᶜ, f x - n ∂μ) + 2 * (∫ x in s, f x * (f x - n) ∂μ) := by
    have hfun : (fun x ↦ max (R - f x) 0 * (2 * n - 2 * f x)) =
        s.indicator (fun x ↦ 2 * (f x * (f x - n)) - 2 * R * (f x - n)) := by
      funext x
      by_cases hx : f x < R
      · rw [indicator_of_mem (show x ∈ s from hx), max_eq_left (sub_nonneg.mpr hx.le)]
        ring
      · rw [indicator_of_notMem (show x ∉ s from hx),
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hx)), zero_mul]
    rw [← htest, hfun, integral_indicator hs, integral_sub (hi.const_mul 2).integrableOn
      (hd.const_mul (2 * R)).integrableOn, integral_const_mul, integral_const_mul,
      eq_neg_of_add_eq_zero_left hz]
    ring
  refine ⟨by rw [hsc]; exact ht, ?_, ?_⟩
  · have htail : R * (∫ x in sᶜ, f x - n ∂μ) ≤ ∫ x in sᶜ, f x * (f x - n) ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hd.const_mul R).integrableOn hi.integrableOn hs.compl
        fun x hx ↦ ?_
      have hx' : R ≤ f x := le_of_not_gt hx
      exact mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr (hR.trans hx'))
    rw [ht, ← integral_add_compl hs hi]
    linarith only [htail]
  · simp_rw [he]
    rw [integral_sub hsq (hf.const_mul n), integral_const_mul, hmean]
    linarith only [hmoment]

/-- With G the squared gradient of f, the positive-part tests require only
sublevel integrability. Increasing the radius gives the full energy bound. -/
theorem integrable_energy_of_posPart_test
    (hm : Measurable f) (hG : ∀ x, 0 ≤ G x)
    (hmom : Integrable f μ ∧ (∫ x, f x ∂μ) = n * μ.real univ ∧
      Integrable (fun x ↦ f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ n * (n + 1) * μ.real univ)
    (htest : ∀ R : ℝ, n ≤ R → IntegrableOn G {x | f x < R} μ ∧
      (∫ x, max (R - f x) 0 * (2 * n - 2 * f x) ∂μ) = ∫ x in {x | f x < R}, G x ∂μ) :
    Integrable G μ ∧ (∫ x, G x ∂μ) ≤ 2 * n * μ.real univ := by
  let s (j : ℕ) := {x | f x < n + j}
  have hmono : Monotone s := fun _ _ hij _ hx ↦
    lt_of_lt_of_le hx (add_le_add_right (Nat.cast_le.mpr hij) n)
  have hcov : (⋃ j, s j) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (f x - n)
    exact mem_iUnion.mpr ⟨j, by change f x < n + j; linarith only [hj]⟩
  have hlocal (j : ℕ) : IntegrableOn G (s j) μ ∧ (∫ x in s j, G x ∂μ) ≤ 2 * n * μ.real univ := by
    have hr : n ≤ n + j := le_add_of_nonneg_right (Nat.cast_nonneg j)
    obtain ⟨hi, ht⟩ := htest _ hr
    obtain ⟨-, h₁, h₂⟩ := setIntegral_energy_of_posPart_test hm hmom hr ht
    exact ⟨hi, h₁.trans h₂⟩
  have hlim : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal (2 * n * μ.real univ) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hcov,
      setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine iSup_le fun j ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hlocal j).1 (.of_forall hG)]
    exact ENNReal.ofReal_le_ofReal (hlocal j).2
  have hmG : AEStronglyMeasurable G μ := by
    have h := AEStronglyMeasurable.iUnion (s := s) fun j ↦ (hlocal j).1.1
    rwa [hcov, Measure.restrict_univ] at h
  have hi : Integrable G μ := ⟨hmG, (hasFiniteIntegral_iff_ofReal (.of_forall hG)).mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb : 0 ≤ 2 * n * μ.real univ := (integral_nonneg hG).trans (hlocal 0).2
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hG)] at hlim
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hb).mp hlim⟩

end LeanGeometry
