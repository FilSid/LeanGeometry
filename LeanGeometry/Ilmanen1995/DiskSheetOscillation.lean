module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Integer limits from a disk oscillation estimate

Compare pairs in the unit disk by translating along the segment
between them. This uses absolute continuity on lines and Fubini on
compact sets, without any uniform pointwise derivative assumption.
-/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal NNReal Topology

private theorem segment_change_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x h : ℂ) (hh : ‖h‖ ≤ 2) :
    ‖f (x+h) - f x‖ ≤ ∫ t in Icc (0:ℝ) 1, 2 * ‖fderiv ℝ f (x + t • h)‖ := by
  let d (t : ℝ) := fderiv ℝ f (x + t • h)
  have hc : Continuous d := (hf.continuous_fderiv one_ne_zero).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hd : Continuous (fun t ↦ d t h) := hc.clm_apply continuous_const
  have he : (∫ t in (0:ℝ)..1, d t h) = f (x+h) - f x := by
    have ht (s : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • h)) (d s h) s := by
      have hs : HasDerivAt (fun t : ℝ ↦ x + t • h) h s := by
        simpa using (((hasDerivAt_id' s).smul_const h).const_add x)
      exact (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt s hs
    simpa only [one_smul,zero_smul,add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ ht s) (hd.intervalIntegrable 0 1)
  rw [← he,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (hd.norm.continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul hc.norm).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc fun t _ ↦ ?_)
  exact ((d t).le_opNorm h).trans ((mul_le_mul_of_nonneg_left hh
    (norm_nonneg (d t))).trans_eq (mul_comm _ _))

private theorem integral_translated_change_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    {h : ℂ} (hh : ‖h‖ ≤ 2) :
    (∫ x in closedBall (0:ℂ) 1, ‖f (x+h) - f x‖) ≤
      2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖ := by
  let B := closedBall (0:ℂ) 1
  let D := closedBall (0:ℂ) 3
  let I := Icc (0 : ℝ) 1
  let g (x : ℂ) := 2 * ‖fderiv ℝ f x‖
  have hg : Continuous g := continuous_const.mul (hf.continuous_fderiv one_ne_zero).norm
  have hc : Continuous (fun p : ℂ × ℝ ↦ g (p.1 + p.2 • h)) :=
    hg.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have hi : Integrable (fun p : ℂ × ℝ ↦ g (p.1 + p.2 • h))
      ((volume.restrict B).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hd : IntegrableOn g D := hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hbound (t : ℝ) (ht : t ∈ I) :
      (∫ x in B, g (x + t • h)) ≤ ∫ x in D, g x := by
    rw [← (measurePreserving_add_right volume (t • h)).setIntegral_image_emb
      (Homeomorph.addRight _).measurableEmbedding]
    refine setIntegral_mono_set hd (ae_of_all _ fun _ ↦ mul_nonneg (by norm_num) (norm_nonneg _))
      (ae_of_all _ ?_)
    rintro _ ⟨x,hx,rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [B] using hx
    have htn : ‖t • h‖ ≤ 2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hh
    simpa [D] using (norm_add_le x (t • h)).trans (by linarith : ‖x‖ + ‖t • h‖ ≤ 3)
  have hfd : Continuous (fun x ↦ ‖f (x+h) - f x‖) :=
    ((hf.continuous.comp (continuous_id'.add continuous_const)).sub hf.continuous).norm
  refine (setIntegral_mono_on (hfd.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hi.integral_prod_left measurableSet_closedBall (fun x _ ↦ segment_change_le hf x h hh)).trans ?_
  rw [integral_integral_swap (f := fun x t ↦ g (x + t • h)) hi]
  refine (setIntegral_mono_on hi.integral_prod_right (integrableOn_const
    (C := ∫ x in D, g x) isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hbound).trans_eq ?_
  simp [I,D,g,measureReal_def,integral_const_mul]

private theorem abs_diff_integral_le {f : ℂ → ℝ} (hf : Continuous f)
    {x : ℂ} (hx : x ∈ closedBall (0:ℂ) 1) :
    |(∫ y in closedBall (0:ℂ) 1, f y) - Real.pi * f x| ≤
      ∫ h in closedBall (0:ℂ) 2, ‖f (x+h) - f x‖ := by
  let B := closedBall (0:ℂ) 1
  let D := closedBall (0:ℂ) 2
  have hi : IntegrableOn f B := hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he : ∫ _ in B, f x = Real.pi * f x := by
    simp [B,measureReal_def,Complex.volume_closedBall]
  have hc : Continuous (fun h ↦ ‖f (x+h) - f x‖) :=
    ((hf.comp (continuous_const.add continuous_id')).sub continuous_const).norm
  rw [← he,← integral_sub hi (integrableOn_const measure_closedBall_lt_top.ne),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft _).measurableEmbedding]
  refine setIntegral_mono_set (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ ?_)
  intro h hh
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  have hh' : ‖x+h‖ ≤ 1 := by simpa only [B,mem_preimage,mem_closedBall,dist_zero_right] using hh
  have hle := norm_sub_le (x+h) x
  rw [add_sub_cancel_left] at hle
  simpa [D] using (show ‖h‖ ≤ 2 by linarith)

/-- A disk estimate for the oscillation of a scalar projected weight.
Only derivatives on the disk of radius three are used. -/
public theorem integral_disk_oscillation_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in closedBall (0:ℂ) 1, |(∫ y in closedBall (0:ℂ) 1, f y) - Real.pi * f x|) ≤
      volume.real (closedBall (0:ℂ) 2) * (2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖) := by
  let B := closedBall (0:ℂ) 1
  let D := closedBall (0:ℂ) 2
  have hi : Integrable (fun p : ℂ × ℂ ↦ ‖f (p.1 + p.2) - f p.1‖)
      ((volume.restrict B).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    have hc := ((hf.continuous.comp ((continuous_fst (Y := ℂ)).add continuous_snd)).sub
      (hf.continuous.comp continuous_fst)).norm
    exact hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hosc : Continuous (fun x ↦ |(∫ y in B, f y) - Real.pi * f x|) :=
    (continuous_const.sub (continuous_const.mul hf.continuous)).abs
  refine (setIntegral_mono_on (hosc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    hi.integral_prod_left measurableSet_closedBall
      (fun _ hx ↦ abs_diff_integral_le hf.continuous hx)).trans ?_
  rw [integral_integral_swap (f := fun x h ↦ ‖f (x+h) - f x‖) hi]
  refine (setIntegral_mono_on hi.integral_prod_right (integrableOn_const
    (C := 2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖) measure_closedBall_lt_top.ne)
    measurableSet_closedBall fun h hh ↦ integral_translated_change_le hf
      (h := h) (by simpa [D] using hh)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

private theorem disk_integer_gap_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    {b d : ℝ} (hgap : ∀ n : ℕ, d ≤ |b - n|) :
    let B := closedBall (0:ℂ) 1
    let Bad := {x ∈ B | f x ∉ range (Nat.cast : ℕ → ℝ)}
    let A := ∫ x in B, f x
    Real.pi * (Real.pi * d) ≤ Real.pi * |Real.pi * b - A| +
      volume.real (closedBall (0:ℂ) 2) * (2 * ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ f x‖) +
      volume.real Bad * (Real.pi * d) := by
  intro B Bad A
  have hB : volume.real B = Real.pi := by simp [B,measureReal_def,Complex.volume_closedBall]
  have hBad : MeasurableSet Bad := measurableSet_closedBall.inter
    (hf.continuous.measurable Nat.isClosedEmbedding_coe_real.isClosed_range.measurableSet.compl)
  have h1 : IntegrableOn (fun _ : ℂ ↦ |Real.pi*b-A|) B :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h2 : IntegrableOn (fun x ↦ |A - Real.pi * f x|) B :=
    (continuous_const.sub (continuous_const.mul hf.continuous)).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h3 : IntegrableOn (Bad.indicator (fun _ ↦ Real.pi*d)) B :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable.indicator hBad
  have hle : (∫ _ in B, Real.pi*d) ≤ ∫ x in B, |Real.pi*b-A| + |A-Real.pi*f x| +
      Bad.indicator (fun _ ↦ Real.pi*d) x := by
    apply setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      ((h1.add h2).add h3) measurableSet_closedBall
    intro x hx
    simp only [Pi.add_apply]
    by_cases h : f x ∈ range (Nat.cast : ℕ → ℝ)
    · obtain ⟨n,hn⟩ := h
      rw [indicator_of_notMem (by exact fun h : x ∈ Bad ↦ h.2 ⟨n,hn⟩),add_zero,← hn]
      refine (mul_le_mul_of_nonneg_left (hgap n) Real.pi_pos.le).trans ?_
      rw [show Real.pi * |b - (n:ℝ)| = |Real.pi * b - Real.pi * n| by
        rw [← mul_sub,abs_mul,abs_of_pos Real.pi_pos]]
      exact abs_sub_le _ A _
    · rw [indicator_of_mem (show x ∈ Bad from ⟨hx,h⟩)]
      exact le_add_of_nonneg_left (by positivity)
  have h12 : IntegrableOn (fun x ↦ |Real.pi*b-A| + |A-Real.pi*f x|) B := h1.add h2
  rw [integral_add h12 h3,integral_add h1 h2,setIntegral_const,setIntegral_const,
    integral_indicator_const _ hBad,measureReal_restrict_apply hBad,inter_eq_left.mpr
      (show Bad ⊆ B from fun _ h ↦ h.1),hB,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hle
  exact hle.trans (add_le_add_left (add_le_add_right (integral_disk_oscillation_le hf) _) _)

/-- A sequence or net of smooth approximate sheet counts cannot converge
in mean to a fractional multiplicity if its total gradient tends to zero
and the exceptional area on which it is not a count tends to zero. -/
public theorem exists_nat_of_disk_oscillation {ι : Type*} {l : Filter ι} [l.NeBot]
    (f : ι → ℂ → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) {b : ℝ}
    (ha : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 1, f i x) l (𝓝 (Real.pi*b)))
    (hg : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ (f i) x‖) l (𝓝 0))
    (hb : Tendsto (fun i ↦ volume {x ∈ closedBall (0:ℂ) 1 |
      f i x ∉ range (Nat.cast : ℕ → ℝ)}) l (𝓝 0)) :
    ∃ n : ℕ, b = n := by
  by_contra hn
  have h : b ∈ (range (Nat.cast : ℕ → ℝ))ᶜ := fun ⟨n,e⟩ ↦ hn ⟨n,e.symm⟩
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp
    Nat.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl b h
  have hgap (n : ℕ) : d ≤ |b - n| := by
    rw [← Real.dist_eq,dist_comm]
    exact not_lt.mp fun ht ↦ hs (Metric.mem_ball.mpr ht) (mem_range_self n)
  have ht := (((tendsto_const_nhds (x := Real.pi)).mul
    ((tendsto_const_nhds (x := Real.pi*b)).sub ha).abs).add
      ((tendsto_const_nhds (x := volume.real (closedBall (0:ℂ) 2))).mul (hg.const_mul 2))).add
        (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb).mul_const (Real.pi*d))
  have he := ge_of_tendsto ht (Eventually.of_forall fun i ↦ disk_integer_gap_le (hf i) hgap)
  simp only [sub_self,abs_zero,mul_zero,ENNReal.toReal_zero,zero_mul,add_zero] at he
  exact he.not_gt (by positivity)

end LeanGeometry.Ilmanen1995
