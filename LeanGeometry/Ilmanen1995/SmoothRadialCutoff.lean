module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth radial cutoffs for material first variation -/

namespace LeanGeometry.Ilmanen1995

open Function Set
open scoped ContDiff InnerProductSpace Topology

/-- A smooth decreasing transition across a prescribed real interval.
Its derivative is nonpositive even at the endpoints of the transition. -/
public theorem exists_smooth_antitone_cutoff {a b : ℝ} (hab : a < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧ (∀ u ≤ a, χ u = 1) ∧
      (∀ u ≥ b, χ u = 0) ∧ (∀ u, deriv χ u ≤ 0) := by
  let θ (u : ℝ) := (b - u) / (b - a)
  let χ := Real.smoothTransition ∘ θ
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.sub contDiff_id).div_const _
  have hAnti : Antitone χ := fun u v huv ↦
    Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right hgap).mpr (sub_le_sub_left huv b))
  refine ⟨χ, Real.smoothTransition.contDiff.comp hθ,
    fun u ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_,
    fun _ ↦ hAnti.deriv_nonpos⟩
  · intro u hu
    exact Real.smoothTransition.one_of_one_le ((one_le_div hgap).mpr (sub_le_sub_left hu b))
  · intro u hu
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hgap.le)

/-- Squared-radius profile for a smooth cutoff which is one through
radius `2R` and vanishes starting at radius `(5/2)R`. -/
public theorem exists_smooth_nonincreasing_radiusSq_cutoff (R : ℝ) (hR : 0 < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧ (∀ u ≤ (2 * R) ^ 2, χ u = 1) ∧
      (∀ u ≥ ((5 / 2) * R) ^ 2, χ u = 0) ∧ (∀ u, deriv χ u ≤ 0) := by
  apply exists_smooth_antitone_cutoff
  nlinarith only [sq_pos_of_pos hR]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of a smooth squared-radius profile in a direction is
the profile derivative times twice the radial pairing with that direction. -/
public theorem fderiv_radiusSq_profile_apply {χ : ℝ → ℝ} {x : E}
    (hχ : DifferentiableAt ℝ χ (‖x‖ ^ 2)) (v : E) :
    fderiv ℝ (fun z : E ↦ χ (‖z‖ ^ 2)) x v = deriv χ (‖x‖ ^ 2) * (2 * ⟪x, v⟫_ℝ) := by
  have hD := hχ.hasDerivAt.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change (fderiv ℝ (χ ∘ (fun z : E ↦ ‖z‖ ^ 2)) x) v = _
  rw [hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

variable [FiniteDimensional ℝ E]

/-- A genuinely smooth, compactly supported radial cutoff for the
weighted position test. Its derivative along each tangential projection
of the position vector is nonpositive. -/
public theorem exists_smooth_radial_cutoff (R : ℝ) (hR : 0 < R) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ EqOn ψ (fun _ ↦ 1) (Metric.ball 0 (2 * R)) ∧
      tsupport ψ ⊆ Metric.ball 0 (3 * R) ∧ HasCompactSupport ψ ∧
      ∀ (L : Submodule ℝ E) (x : E), fderiv ℝ ψ x (L.starProjection x) ≤ 0 := by
  obtain ⟨χ, hχ, hRange, hOne, hZero, hDeriv⟩ := exists_smooth_nonincreasing_radiusSq_cutoff R hR
  let ψ (x : E) := χ (‖x‖ ^ 2)
  have hC : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_norm_sq ℝ)
  have hClosed : tsupport ψ ⊆ Metric.closedBall 0 ((5 / 2) * R) := by
    apply closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hOut
    have hxNorm : (5 / 2) * R < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hOut
    have hSq : ((5 / 2) * R) ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hxNorm.le 2
    exact hx (hZero _ hSq)
  refine ⟨ψ, hC, fun x ↦ hRange _, ?_,
    hClosed.trans (Metric.closedBall_subset_ball (by linarith)),
    (isCompact_closedBall (0 : E) ((5 / 2) * R)).of_isClosed_subset isClosed_closure hClosed, ?_⟩
  · intro x hx
    have hxNorm : ‖x‖ < 2 * R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact hOne _ (pow_le_pow_left₀ (norm_nonneg _) hxNorm.le 2)
  · intro L x
    change fderiv ℝ (fun z : E ↦ χ (‖z‖ ^ 2)) x (L.starProjection x) ≤ 0
    rw [fderiv_radiusSq_profile_apply (hχ.differentiable (by simp) _)]
    have hInner : 0 ≤ ⟪x, L.starProjection x⟫_ℝ := by
      rw [real_inner_comm]
      exact L.re_inner_starProjection_nonneg x
    exact mul_nonpos_of_nonpos_of_nonneg (hDeriv _) (mul_nonneg (by norm_num) hInner)

end LeanGeometry.Ilmanen1995
