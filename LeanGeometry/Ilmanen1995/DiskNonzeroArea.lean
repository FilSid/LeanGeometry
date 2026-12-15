module

public import LeanGeometry.Ilmanen1995.DiskSheetOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The area of the support of a nontrivial approximate count -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal NNReal Topology

private theorem disk_zero_set_bound {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    let B := closedBall (0:ℂ) 1
    (Real.pi - volume.real {x ∈ B | f x ≠ 0}) * (∫ x in B, f x) ≤
      volume.real (closedBall (0:ℂ) 2) * (2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖) := by
  intro B
  let A := ∫ x in B, f x
  let D := {x ∈ B | f x ≠ 0}
  have hB : volume.real B = Real.pi := by simp [B,measureReal_def,Complex.volume_closedBall]
  have hD : MeasurableSet D := measurableSet_closedBall.inter
    (hf.continuous.measurable (measurableSet_singleton (0:ℝ)).compl)
  have hZ : MeasurableSet (B \ D) := measurableSet_closedBall.diff hD
  have hZ' : B \ D ⊆ B := sdiff_subset
  have hi : IntegrableOn (fun x ↦ |A - Real.pi * f x|) B :=
    (continuous_const.sub (continuous_const.mul hf.continuous)).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [← hB,← measureReal_sdiff (show D ⊆ B from fun _ hx ↦ hx.1) hD measure_closedBall_lt_top.ne,
    ← smul_eq_mul,
    ← setIntegral_const]
  refine le_trans ?_ (integral_disk_oscillation_le hf)
  refine le_trans ?_ (setIntegral_mono_set hi (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ hZ'))
  refine setIntegral_mono_on (integrableOn_const ((measure_mono hZ').trans_lt
    measure_closedBall_lt_top).ne) (hi.mono_set hZ') hZ fun x hx ↦ ?_
  have he : f x = 0 := not_ne_iff.mp (fun hn ↦ hx.2 ⟨hx.1,hn⟩)
  rw [he,mul_zero,sub_zero]
  exact le_abs_self _

/-- A positive lower bound on the integral and vanishing total variation
force the nonzero set to occupy asymptotically the entire disk. -/
public theorem eventually_lt_volume_disk_nonzero {ι : Type*} {l : Filter ι}
    (f : ι → ℂ → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᶠ i in l, c ≤ ∫ x in closedBall (0:ℂ) 1, f i x)
    (hg : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ (f i) x‖) l (𝓝 0))
    {d : ℝ} (hd0 : 0 ≤ d) (hd : d < Real.pi) :
    ∀ᶠ i in l, ENNReal.ofReal d < volume {x ∈ closedBall (0:ℂ) 1 | f i x ≠ 0} := by
  have ht := (hg.const_mul 2).const_mul (volume.real (closedBall (0:ℂ) 2))
  rw [mul_zero,mul_zero] at ht
  filter_upwards [ha,ht.eventually_lt_const (mul_pos (sub_pos.mpr hd) hc)] with i hi hlt
  by_contra! hn
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal hd0] at hle
  exact hlt.not_ge ((mul_le_mul (sub_le_sub_left hle _) hi hc.le
      ((sub_pos.mpr hd).le.trans (sub_le_sub_left hle _))).trans (disk_zero_set_bound (hf i)))

end LeanGeometry.Ilmanen1995
