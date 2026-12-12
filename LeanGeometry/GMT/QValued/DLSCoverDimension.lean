module

public import LeanGeometry.GMT.QValued.DLSOpenCovers

/-! # A covering criterion for dimension reduction

Decompose the set by the scale below which every ball admits a cheap
cover. On each piece, iterate the estimate with the outer measures
defining Hausdorff measure. This avoids assuming that the Hausdorff
measure is locally finite before establishing the dimension bound.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Set Filter Metric TopologicalSpace Bornology
open scoped ENNReal NNReal Topology

variable {E : Type*} [MetricSpace E] {A : Set E} {s : ℝ}

/-- A cover with a factor of two to spare in diameter. -/
@[expose] def DLSLocalCover (A : Set E) (s : ℝ) (x : E) (r : ℝ) : Prop :=
  ∃ U : ℕ → Set E, A ∩ closedBall x r ⊆ ⋃ j, U j ∧
    (∑' j, ediam (U j) ^ s) ≤ (ENNReal.ofReal r / 2) ^ s

private theorem cover_pre_le (hs : 0 < s) {R : ℝ}
    (h : ∀ x ∈ A, ∀ r ∈ Ioc 0 R, DLSLocalCover A s x r)
    (δ : ℝ≥0∞) (n : ℕ) (T : Set E) (hT : ediam T ≤ ENNReal.ofReal R)
    (hn : ediam T ≤ (2:ℝ≥0∞)^n * δ) :
    OuterMeasure.mkMetric'.pre (fun U : Set E => ediam U ^ s) δ (A ∩ T) ≤ ediam T ^ s := by
  induction n generalizing T with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (measure_mono inter_subset_right).trans (OuterMeasure.mkMetric'.pre_le hn)
  | succ n ih =>
    by_cases hδ : ediam T ≤ δ
    · exact (measure_mono inter_subset_right).trans (OuterMeasure.mkMetric'.pre_le hδ)
    rcases (A ∩ T).eq_empty_or_nonempty with he|⟨x,hx,hx'⟩
    · simp [he]
    have hfin := (hT.trans_lt ENNReal.ofReal_lt_top).ne
    have hpos : 0 < ediam T := lt_of_le_of_lt bot_le (not_le.mp hδ)
    have hr : diam T ∈ Ioc 0 R := by
      have hR := ENNReal.ofReal_pos.mp (hpos.trans_le hT)
      exact ⟨ENNReal.toReal_pos hpos.ne' hfin,
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT).trans_eq (ENNReal.toReal_ofReal hR.le)⟩
    obtain ⟨U,hU,hu⟩ := h x hx _ hr
    rw [diam,ENNReal.ofReal_toReal hfin] at hu
    have hsub : A ∩ T ⊆ ⋃ j, A ∩ U j := by
      intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hU ⟨hy.1,mem_closedBall.mpr
        (dist_le_diam_of_mem' hfin hy.2 hx')⟩)
      exact mem_iUnion.mpr ⟨j,hy.1,hj⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum (g:=fun j => ediam (U j) ^ s) ?_).trans
      (hu.trans (ENNReal.rpow_le_rpow ENNReal.half_le_self hs.le))
    intro j
    have hj : ediam (U j) ≤ ediam T / 2 := (ENNReal.rpow_le_rpow_iff hs).mp
      ((ENNReal.le_tsum (f:=fun i => ediam (U i)^s) j).trans hu)
    apply ih _ (hj.trans (ENNReal.half_le_self.trans hT))
    refine hj.trans ((ENNReal.div_le_iff' (by norm_num) (by norm_num)).mpr ?_)
    rw [pow_succ',mul_assoc] at hn
    exact hn

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private theorem cover_dim_le (hs : 0 < s) {R : ℝ} (hR : 0 < R)
    (h : ∀ x ∈ A, ∀ r ∈ Ioc 0 R, DLSLocalCover A s x r) :
    dimH A ≤ ENNReal.ofReal s := by
  by_contra! hn
  obtain ⟨x,_,hx⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hn
  let T := ball x (R/2)
  have hp : 0 < R/2 := by positivity
  have hT : ediam T ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (show ediam T ≠ ∞ from isBounded_ball.ediam_ne_top)]
    exact ENNReal.ofReal_le_ofReal ((diam_ball hp.le).trans (by linarith))
  have hfin := (hT.trans_lt ENNReal.ofReal_lt_top).ne
  have hl : μH[s] (A ∩ T) ≤ ediam T ^ s := by
    simp only [Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,OuterMeasure.mkMetric,
      OuterMeasure.mkMetric',OuterMeasure.iSup_apply]
    refine iSup₂_le fun δ hδ => ?_
    let ε := min δ 1
    have hε : 0 < ε := lt_min hδ one_pos
    have hε' : ε ≠ ∞ := ((min_le_right ..).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hfin hε.ne').ne
    have hl : (n:ℝ≥0∞) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    exact cover_pre_le hs h δ n T hT
      (((ENNReal.div_le_iff hε.ne' hε').mp hn.le).trans (mul_le_mul' hl (min_le_left ..)))
  have he := hx (A ∩ T) (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hp)))
  have hz : dimH (A ∩ T) ≤ ((s.toNNReal:ℝ≥0):ℝ≥0∞) := by
    apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal _ hs.le]
    exact (hl.trans_lt (ENNReal.rpow_lt_top_of_nonneg hs.le hfin)).ne
  exact he.not_ge hz

/-- If every point admits efficient covers at every sufficiently small
radius, the dimension of the whole set is bounded by the exponent. -/
theorem dls_dimH_le_of_local_covers (hs : 0 < s)
    (h : ∀ x ∈ A, ∀ᶠ r in 𝓝[>] (0:ℝ), DLSLocalCover A s x r) :
    dimH A ≤ ENNReal.ofReal s := by
  let R (n : ℕ) := 1 / ((n:ℝ) + 1)
  let S (n : ℕ) := {x | x ∈ A ∧ ∀ r ∈ Ioc 0 (R n), DLSLocalCover A s x r}
  have hsub : A ⊆ ⋃ n, S n := by
    intro x hx
    obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h x hx)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hb
    exact mem_iUnion.mpr ⟨n,hx,fun _ hr => h ⟨hr.1,hr.2.trans hn.le⟩⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun n => cover_dim_le hs (R:=R n) (by unfold R; positivity) ?_
  intro x hx r hr
  obtain ⟨U,hU,hu⟩ := hx.2 r hr
  exact ⟨U,fun _ hy => hU ⟨hy.1.1,hy.2⟩,hu⟩

end LeanGeometry.QValued
