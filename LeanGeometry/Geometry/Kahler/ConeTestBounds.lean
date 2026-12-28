module

public import LeanGeometry.Geometry.Kahler.ConeCutoff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Removing cutoffs from products of the two potentials

In Xu–Zhang §4, the test η(f) ψ(u) is supported on a sublevel of the
soliton potential f. The ranges of both potentials there lie in compact
intervals. Bounds on the coefficients and their derivatives allow the
local energy of u to replace any global assumption on that energy.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f u : X → ℝ} {a b C : ℝ} {η ψ : ℝ → ℝ}

omit [MeasurableSpace X] in
private theorem test_bound (hf : ∀ x, a ≤ f x) (hu : ∀ x, f x ≤ b → |u x| ≤ C)
    (hη : Continuous η) (hψ : Continuous ψ) :
    ∃ M, ∀ x, f x ≤ b → ‖η (f x) * ψ (u x)‖ ≤ M := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ η p.1 * ψ p.2) :=
    (hη.comp continuous_fst).mul (hψ.comp continuous_snd)
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := -C) (b := C))).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨M, fun x hx ↦ hM (f x, u x) ⟨⟨hf x, hx⟩, abs_le.mp (hu x hx)⟩⟩

private theorem integrable_test_mul (hf : Measurable f) (hu : Measurable u)
    (hf₀ : ∀ x, a ≤ f x) (hu₀ : ∀ x, f x ≤ b → |u x| ≤ C)
    (hη : Continuous η) (hψ : Continuous ψ) (hz : ∀ t, b < t → η t = 0)
    {g : X → ℝ} (hg : IntegrableOn g {x | f x ≤ b} μ) :
    Integrable (fun x ↦ η (f x) * ψ (u x) * g x) μ := by
  let K := {x | f x ≤ b}
  have hK : MeasurableSet K := measurableSet_le hf measurable_const
  obtain ⟨M,hM⟩ := test_bound hf₀ hu₀ hη hψ
  have hi : Integrable g (μ.restrict K) := hg
  have hF : IntegrableOn (fun x ↦ η (f x) * ψ (u x) * g x) K μ :=
    hi.bdd_mul ((hη.measurable.comp hf).mul (hψ.measurable.comp hu)).aestronglyMeasurable
      ((ae_restrict_mem hK).mono hM)
  refine ((integrable_indicator_iff hK).mpr hF).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx _
  · simp only [indicator_of_notMem hx, hz (f x) (lt_of_not_ge hx), zero_mul]

variable [IsFiniteMeasure μ]

/-- The product tests in the weak formulation, with the affine drift
written as `2 * (c + f)`. The hypotheses on the cutoffs are for the given
test only, so the cutoff sequence can depend on its support. -/
theorem product_test_of_cutoffs {G U : X → ℝ} {c d : ℝ}
    (hf : Measurable f) (hu : Measurable u)
    (hf₀ : ∃ a, ∀ x, a ≤ f x) (hu₀ : ∀ b : ℝ, ∃ C, ∀ x, f x ≤ b → |u x| ≤ C)
    (hG : Integrable G μ) (hU : ∀ b, IntegrableOn U {x | f x ≤ b} μ)
    (hU₀ : ∀ᵐ x ∂μ, 0 ≤ U x)
    (η ψ : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hψ : ContDiff ℝ 1 ψ)
    {b : ℝ} (hcut : ∀ t, b ≤ t → η t = 0)
    {χ B A : ℕ → X → ℝ}
    (hχ : ∀ j, Measurable (χ j)) (hχ₀ : ∀ j, ∀ᵐ x ∂μ, χ j x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ᵐ x ∂μ, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    (hB : ∀ j, Integrable (B j) μ) (hB₀ : ∀ j, ∀ᵐ x ∂μ, 0 ≤ B j x)
    (hBlim : Tendsto (fun j ↦ ∫ x, B j x ∂μ) atTop (𝓝 0))
    (hA : ∀ j, Measurable (A j)) (hpair : ∀ j, ∀ᵐ x ∂μ, A j x ^ 2 ≤ U x * B j x)
    (htest : ∀ j,
      let H := fun x ↦ η (f x) * ψ (u x) * d +
        deriv η (f x) * ψ (u x) * (2 * (c + f x) - G x) + η (f x) * deriv ψ (u x) * U x
      (∫ x, χ j x * H x + η (f x) * ψ (u x) * A j x ∂μ) = 0) :
    let H := fun x ↦ η (f x) * ψ (u x) * d +
      deriv η (f x) * ψ (u x) * (2 * (c + f x) - G x) + η (f x) * deriv ψ (u x) * U x
    Integrable H μ ∧ (∫ x, H x ∂μ) = 0 := by
  intro H
  obtain ⟨a,ha⟩ := hf₀
  obtain ⟨C,hC⟩ := hu₀ b
  let K := {x | f x ≤ b}
  have hK : MeasurableSet K := measurableSet_le hf measurable_const
  have hz (t : ℝ) (ht : b < t) : η t = 0 := hcut t ht.le
  have hdz (t : ℝ) (ht : b < t) : deriv η t = 0 := by
    have he : η =ᶠ[𝓝 t] fun _ ↦ 0 := (lt_mem_nhds ht).mono fun s hs ↦ hz s hs
    rw [he.deriv_eq, deriv_const]
  have hD : IntegrableOn (fun x ↦ 2 * (c + f x) - G x) K μ := by
    apply IntegrableOn.sub _ hG.integrableOn
    have hcont : Continuous (fun t : ℝ ↦ 2 * (c + t)) :=
      continuous_const.mul (continuous_const.add continuous_id)
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact IntegrableOn.of_bound (measure_lt_top _ _) (hcont.measurable.comp hf).aestronglyMeasurable
      M ((ae_restrict_mem hK).mono fun x hx ↦ hM (f x) ⟨ha x, hx⟩)
  have hH : Integrable H μ := by
    have hd := integrable_test_mul hf hu ha hC hη.continuous hψ.continuous hz
      (integrable_const d).integrableOn (μ := μ)
    have hdη := integrable_test_mul hf hu ha hC (hη.continuous_deriv le_rfl) hψ.continuous hdz hD
    have hdψ := integrable_test_mul hf hu ha hC hη.continuous (hψ.continuous_deriv le_rfl) hz (hU b)
    exact (hd.add hdη).add hdψ
  have hM := (hη.continuous.measurable.comp hf).mul (hψ.continuous.measurable.comp hu)
  obtain ⟨M,hbound⟩ := test_bound ha hC hη.continuous hψ.continuous
  have hI : Integrable (K.indicator U) μ := (integrable_indicator_iff hK).mpr (hU b)
  refine ⟨hH, integral_eq_zero_of_cutoff hH hχ hχ₀ hχlim (hI.const_mul (M ^ 2)) ?_
    hB hB₀ hBlim (fun j ↦ (hM.mul (hA j)).aestronglyMeasurable) ?_ htest⟩
  · filter_upwards [hU₀] with x hx
    refine mul_nonneg (sq_nonneg _) ?_
    by_cases h : x ∈ K
    · rwa [indicator_of_mem h]
    · exact (indicator_of_notMem h U).ge
  · intro j
    filter_upwards [hpair j] with x hx
    change (η (f x) * ψ (u x) * A j x) ^ 2 ≤ M ^ 2 * K.indicator U x * B j x
    by_cases h : x ∈ K
    · have hm := hbound x h
      rw [Real.norm_eq_abs] at hm
      rw [indicator_of_mem h, mul_pow, mul_assoc]
      exact mul_le_mul (sq_le_sq.mpr (hm.trans (le_abs_self _))) hx (sq_nonneg _) (sq_nonneg _)
    · simp only [indicator_of_notMem h, hz (f x) (lt_of_not_ge h), mul_zero, zero_mul,
        sq, le_refl]

end LeanGeometry.Kahler
