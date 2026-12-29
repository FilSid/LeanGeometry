module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Uniform smooth approximation in parabolic Hölder spaces

A normalized nonnegative bump averages translates of a function. Since the
parabolic weight is invariant under simultaneous translation of both points,
this preserves the same Hölder bound. The domain may be noncompact.
-/

public section
namespace LeanGeometry

open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology

variable {E : Type*} [NormedAddCommGroup E]
variable {α C K : ℝ}

private theorem uniformContinuous_of_parabolic_bound (hα : 0 < α) (f : E × ℝ → ℝ)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) :
    UniformContinuous f := by
  let modulus : E × ℝ → ℝ := fun p ↦ K * (‖p.1‖ ^ 2 + |p.2|) ^ (α / 2)
  have hhalf := half_pos hα
  have hmod : Continuous modulus :=
    continuous_const.mul ((Real.continuous_rpow_const hhalf.le).comp
      ((continuous_fst.norm.pow 2).add continuous_snd.abs))
  have hzero : modulus 0 = 0 := by simp [modulus, Real.zero_rpow hhalf.ne']
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hmod.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
  have h := hd (x := p - q) (by rwa [dist_zero_right, ← dist_eq_norm])
  rw [hzero, dist_zero_right, Real.norm_eq_abs] at h
  rw [dist_eq_norm]
  refine (hK p q).trans_lt ?_
  rw [dist_eq_norm]
  exact (le_abs_self (modulus (p - q))).trans_lt h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem norm_bump_average_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E))
    (g : E → ℝ) (hg : ∀ x, ‖g x‖ ≤ C) : ‖∫ x, φ.normed μ x * g x ∂μ‖ ≤ C := by
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const C) ?_).trans_eq ?_
  · exact Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed x)]
      exact mul_le_mul_of_nonneg_left (hg x) (φ.nonneg_normed x)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

private theorem norm_bump_average_sub_le [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (φ : ContDiffBump (0 : E))
    (f : E → ℝ) (hf : Continuous f) (p q : E)
    (h : ∀ t, ‖f (p - t) - f (q - t)‖ ≤ C) :
    ‖(φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) p - (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) q‖ ≤ C := by
  have he : ConvolutionExists (φ.normed μ) f (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hf.locallyIntegrable
  rw [convolution_def, convolution_def, ← integral_sub (he p).integrable (he q).integrable]
  simp only [lsmul_apply, smul_eq_mul, ← mul_sub]
  exact norm_bump_average_le φ (fun t ↦ f (p - t) - f (q - t)) h

/-- A bounded parabolic Hölder function on the full space-time cylinder
has a uniformly convergent sequence of smooth approximants with the same
supremum bound and the same parabolic Hölder bound. -/
theorem exists_smooth_parabolic_approximation (hα : 0 < α) (f : E × ℝ → ℝ)
    (hC : ∀ p, ‖f p‖ ≤ C)
    (hK : ∀ p q, ‖f p - f q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) :
    ∃ u : ℕ → E × ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j p, ‖u j p‖ ≤ C) ∧
      (∀ j p q, ‖u j p - u j q‖ ≤ K * (dist p.1 q.1 ^ 2 + |p.2 - q.2|) ^ (α / 2)) ∧
      TendstoUniformly u f atTop := by
  borelize E
  let μ : Measure (E × ℝ) := Measure.addHaar
  let r : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by
    unfold r
    positivity
  let φ : ℕ → ContDiffBump (0 : E × ℝ) := fun j ↦
    ⟨r j / 2, r j, half_pos (hr j), half_lt_self (hr j)⟩
  have hf := uniformContinuous_of_parabolic_bound hα f hK
  refine ⟨fun j ↦ (φ j).normed μ ⋆[lsmul ℝ ℝ, μ] f, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (φ j).hasCompactSupport_normed.contDiff_convolution_left _
      (φ j).contDiff_normed hf.continuous.locallyIntegrable
  · intro j p
    exact norm_bump_average_le (μ := μ) (φ j) (fun t ↦ f (p - t)) (fun t ↦ hC (p - t))
  · intro j p q
    apply norm_bump_average_sub_le (φ j) f hf.continuous p q
    intro t
    simpa only [Prod.fst_sub, Prod.snd_sub, dist_sub_right, sub_sub_sub_cancel_right]
      using hK (p - t) (q - t)
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj p
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    apply ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    exact fun x hx ↦ (hd ((Metric.mem_ball.mp hx).trans hj)).le

end LeanGeometry
