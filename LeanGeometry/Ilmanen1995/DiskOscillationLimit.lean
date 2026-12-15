module

public import LeanGeometry.Ilmanen1995.DiskSheetOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Integrals on subregions of the counting disk -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal NNReal Topology

private theorem measure_mul_disk_abs_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    {U : Set ℂ} (hU : U ⊆ closedBall (0:ℂ) 1) :
    let A := ∫ x in closedBall (0:ℂ) 1, f x
    |volume.real U * A - Real.pi * ∫ y in U, f y| ≤
      volume.real (closedBall (0:ℂ) 2) * (2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖) := by
  intro A
  let B := closedBall (0:ℂ) 1
  have hf' : IntegrableOn f B := hf.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)
  have hi : IntegrableOn (fun x ↦ |A - Real.pi * f x|) B :=
    (continuous_const.sub (continuous_const.mul hf.continuous)).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hu : IntegrableOn (fun _ ↦ A) U :=
    integrableOn_const ((measure_mono hU).trans_lt measure_closedBall_lt_top).ne
  rw [← smul_eq_mul,← setIntegral_const,← integral_const_mul,← integral_sub hu
    ((hf'.mono_set hU).integrable.const_mul _)]
  refine le_trans (abs_integral_le_integral_abs) ?_
  exact (setIntegral_mono_set hi (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ hU)).trans
    (integral_disk_oscillation_le hf)

/-- With vanishing total variation, the mean on the unit disk determines
the integral over each of its measurable subsets. -/
public theorem tendsto_setIntegral_of_disk_oscillation {ι : Type*} {l : Filter ι}
    (f : ι → ℂ → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) {b : ℝ}
    (ha : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 1, f i x) l (𝓝 (Real.pi*b)))
    (hg : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ (f i) x‖) l (𝓝 0))
    {U : Set ℂ} (hU : U ⊆ closedBall (0:ℂ) 1) :
    Tendsto (fun i ↦ ∫ x in U, f i x) l (𝓝 (b * volume.real U)) := by
  let A (i : ι) := ∫ x in closedBall (0:ℂ) 1, f i x
  let J (i : ι) := ∫ x in U, f i x
  have ht : Tendsto (fun i ↦ volume.real U * A i - Real.pi * J i) l (𝓝 0) := by
    have hu := (hg.const_mul 2).const_mul (volume.real (closedBall (0:ℂ) 2))
    rw [mul_zero,mul_zero] at hu
    exact squeeze_zero_norm (fun i ↦ by rw [Real.norm_eq_abs]; exact measure_mul_disk_abs_le (hf i) hU) hu
  have h := ((ha.const_mul (volume.real U)).sub ht).div_const Real.pi
  rw [sub_zero,show volume.real U * (Real.pi*b) / Real.pi = b * volume.real U by
    field_simp] at h
  refine h.congr' (Eventually.of_forall fun i ↦ ?_)
  change (volume.real U * A i - (volume.real U * A i - Real.pi * J i)) / Real.pi = J i
  rw [sub_sub_cancel]
  field_simp

end LeanGeometry.Ilmanen1995
