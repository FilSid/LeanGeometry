module

public import LeanGeometry.Ilmanen1995.DiskOscillationLimit
public import LeanGeometry.Ilmanen1995.VagueCurvatureBudget

/-! # Identifying a projected measure using localized area bounds -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology Metric
open scoped ContDiff ENNReal NNReal Topology

/-- An upper bound for the projected integrals on compact subsets
determines the full projected distribution if the total masses agree. -/
public theorem map_restrict_eq_of_disk_oscillation
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot]
    {μ : ι → Measure X} [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    {V : Measure X} [V.Regular] (hV : VagueMeasureTendsto μ l V)
    {p : X → ℂ} (hp : Continuous p) {C : Set X} (hC : IsCompact C)
    {b : ℝ} (hb : 0 ≤ b) (he : V C = ENNReal.ofReal (Real.pi*b))
    (f : ι → ℂ → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i))
    (ha : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 1, f i x) l (𝓝 (Real.pi*b)))
    (hg : Tendsto (fun i ↦ ∫ x in closedBall (0:ℂ) 3, ‖fderiv ℝ (f i) x‖) l (𝓝 0))
    (hu : ∀ i, ∀ U : Set ℂ, IsCompact U → U ⊆ closedBall (0:ℂ) 1 →
      ENNReal.ofReal (∫ y in U, f i y) ≤ μ i (C ∩ p ⁻¹' U)) :
    (V.restrict C).map p = ENNReal.ofReal b • volume.restrict (closedBall (0:ℂ) 1) := by
  let B := closedBall (0:ℂ) 1
  let ν := (V.restrict C).map p
  have hk (U : Set ℂ) (hU : IsCompact U) (hs : U ⊆ B) :
      ENNReal.ofReal b * volume U ≤ ν U := by
    have ht := ENNReal.tendsto_ofReal (tendsto_setIntegral_of_disk_oscillation f hf ha hg hs)
    rw [ENNReal.ofReal_mul hb,measureReal_def,ENNReal.ofReal_toReal hU.measure_lt_top.ne] at ht
    unfold ν
    rw [Measure.map_apply hp.measurable hU.measurableSet,Measure.restrict_apply' hC.measurableSet,
      inter_comm]
    by_contra! hh
    obtain ⟨d,hd,hd'⟩ := exists_between hh
    have hcompact := hC.inter_right (hU.isClosed.preimage hp)
    obtain ⟨i,hi,hj⟩ := ((ht.eventually_const_lt hd').and
      (hV.eventually_measure_compact_lt hcompact hd)).exists
    exact hj.not_ge (hi.le.trans (hu i U hU hs))
  let σ := ENNReal.ofReal b • (volume.restrict B)
  have htot : σ univ = ν univ := by
    unfold σ ν
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Measure.map_apply hp.measurable
      MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,he]
    rw [ENNReal.ofReal_mul Real.pi_pos.le,mul_comm]
    simp [B,Complex.volume_closedBall]
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  let : IsFiniteMeasure σ := ⟨htot.trans_lt (by
    unfold ν
    rw [Measure.map_apply hp.measurable MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,he]
    exact ENNReal.ofReal_lt_top)⟩
  refine (Measure.eq_of_le_of_measure_univ_eq (μ := σ) ?_ htot).symm
  refine Measure.le_iff.mpr fun U hU ↦ ?_
  rw [hU.measure_eq_iSup_isCompact σ]
  refine iSup_le fun K ↦ iSup_le fun hsub ↦ iSup_le fun hK ↦ ?_
  unfold σ
  rw [smul_apply,smul_eq_mul,Measure.restrict_apply hK.measurableSet]
  exact (hk _ (hK.inter_right isClosed_closedBall) inter_subset_right).trans
    (measure_mono (inter_subset_left.trans hsub))

end LeanGeometry.Ilmanen1995
