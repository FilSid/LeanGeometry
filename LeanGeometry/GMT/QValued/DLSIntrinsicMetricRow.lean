module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Countable rows of scalar Lᵖ classes

For DLS (4.3) the supremum over the probes is inside the Lᵖ norm.
The order on Lᵖ lets us take that supremum for a countable family
dominated by an Lᵖ function, even for p = ∞. Completeness follows by
taking limits of the envelopes of the differences to a fixed row.
This avoids the partition formula in (4.5).
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Scalar Lᵖ classes with a common pointwise Lᵖ bound. -/
@[ext] structure DLSProbeRow {X : Type*} [MeasurableSpace X] (p : ℝ≥0∞) (μ : Measure X) where
  entry : ℕ → Lp ℝ p μ
  majorized : ∃ b : Lp ℝ p μ, ∀ i, |entry i| ≤ b

namespace DLSProbeRow
variable {X : Type*} [MeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}

/-- Build a row from concrete scalar functions and a common majorant. -/
@[expose] def ofBound {f : ℕ → X → ℝ} {b : X → ℝ}
    (hf : ∀ i, MemLp (f i) p μ) (hb : MemLp b p μ)
    (h : ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ b x) : DLSProbeRow p μ where
  entry i := (hf i).toLp _
  majorized := by
    refine ⟨hb.toLp _,fun i => (Lp.coeFn_le _ _).mp ?_⟩
    filter_upwards [Lp.coeFn_abs ((hf i).toLp _),(hf i).coeFn_toLp,hb.coeFn_toLp,h i]
      with x hx hy hz he
    rwa [hx,hy,hz]

private theorem abs_entry_le {u : DLSProbeRow p μ} {b : Lp ℝ p μ}
    (h : ∀ i, |u.entry i| ≤ b) : ∀ᵐ x ∂μ, ∀ i, |u.entry i x| ≤ b x := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(Lp.coeFn_le _ _).mpr (h i),Lp.coeFn_abs (u.entry i)] with x hx he
  exact he.symm.trans_le hx

private theorem envelope_memLp (u : DLSProbeRow p μ) :
    MemLp (fun x => ⨆ i, |u.entry i x|) p μ := by
  obtain ⟨b,hb⟩ := u.majorized
  apply (Lp.memLp b).mono'
  · exact (AEMeasurable.iSup (fun i =>
      (Lp.memLp (u.entry i)).abs.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  filter_upwards [abs_entry_le hb] with x hx
  have hbdd : BddAbove (range (fun i => |u.entry i x|)) := ⟨b x,forall_mem_range.mpr hx⟩
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_ciSup hbdd 0))]
  exact ciSup_le hx

/-- The pointwise supremum of the absolute values of the entries. -/
def envelope (u : DLSProbeRow p μ) : Lp ℝ p μ :=
  u.envelope_memLp.toLp _

theorem envelope_ae (u : DLSProbeRow p μ) :
    (u.envelope : X → ℝ) =ᵐ[μ] fun x => ⨆ i, |u.entry i x| :=
  u.envelope_memLp.coeFn_toLp

theorem entry_le (u : DLSProbeRow p μ) (i : ℕ) : |u.entry i| ≤ u.envelope := by
  obtain ⟨b,hb⟩ := u.majorized
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [u.envelope_ae,abs_entry_le hb,Lp.coeFn_abs (u.entry i)] with x hx h he
  rw [he,hx]
  exact le_ciSup ⟨b x,forall_mem_range.mpr h⟩ i

theorem envelope_le (u : DLSProbeRow p μ) {b : Lp ℝ p μ}
    (h : ∀ i, |u.entry i| ≤ b) : u.envelope ≤ b := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [u.envelope_ae,abs_entry_le h] with x hx hh using hx.trans_le (ciSup_le hh)

theorem envelope_nonneg (u : DLSProbeRow p μ) : 0 ≤ u.envelope :=
  (abs_nonneg _).trans (u.entry_le 0)

private theorem diff_le (a b : Lp ℝ p μ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

/-- Pointwise ℓ∞ distance between two rows, as an Lᵖ class. -/
def gap (u v : DLSProbeRow p μ) : Lp ℝ p μ :=
  envelope ⟨fun i => u.entry i - v.entry i, u.envelope + v.envelope,
    fun i => (diff_le _ _).trans (add_le_add (u.entry_le i) (v.entry_le i))⟩

theorem entry_sub_le (u v : DLSProbeRow p μ) (i : ℕ) :
    |u.entry i - v.entry i| ≤ u.gap v :=
  entry_le _ i

theorem gap_le (u v : DLSProbeRow p μ) {b : Lp ℝ p μ}
    (h : ∀ i, |u.entry i - v.entry i| ≤ b) : u.gap v ≤ b :=
  envelope_le _ h

theorem gap_nonneg (u v : DLSProbeRow p μ) : 0 ≤ u.gap v :=
  (abs_nonneg _).trans (u.entry_sub_le v 0)

theorem gap_comm (u v : DLSProbeRow p μ) : u.gap v = v.gap u := by
  apply le_antisymm
  · exact u.gap_le v fun i => (abs_sub_comm _ _).trans_le (v.entry_sub_le u i)
  · exact v.gap_le u fun i => (abs_sub_comm _ _).trans_le (u.entry_sub_le v i)

theorem gap_triangle (u v w : DLSProbeRow p μ) : u.gap w ≤ u.gap v + v.gap w := by
  apply gap_le
  intro i
  rw [← sub_add_sub_cancel (u.entry i) (v.entry i) (w.entry i)]
  exact (abs_add_le _ _).trans (add_le_add (u.entry_sub_le v i) (v.entry_sub_le w i))

theorem envelope_sub_le (u v : DLSProbeRow p μ) : |u.envelope - v.envelope| ≤ u.gap v := by
  have H (a b : DLSProbeRow p μ) : a.envelope ≤ a.gap b + b.envelope := by
    apply envelope_le
    intro i
    rw [← sub_add_cancel (a.entry i) (b.entry i)]
    exact (abs_add_le _ _).trans (add_le_add (a.entry_sub_le b i) (b.entry_le i))
  rw [abs_le',neg_sub]
  exact ⟨sub_le_iff_le_add.mpr (H u v),sub_le_iff_le_add.mpr ((H v u).trans_eq
    (congrArg (· + u.envelope) (gap_comm v u)))⟩

theorem entry_sub_le_ae (u v : DLSProbeRow p μ) :
    ∀ᵐ x ∂μ, ∀ i, |u.entry i x - v.entry i x| ≤ u.gap v x := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(Lp.coeFn_le _ _).mpr (u.entry_sub_le v i),
    Lp.coeFn_abs (u.entry i - v.entry i),Lp.coeFn_sub (u.entry i) (v.entry i)] with x hx he hsub
  rwa [he,hsub,Pi.sub_apply] at hx

theorem gap_ae (u v : DLSProbeRow p μ) :
    (u.gap v : X → ℝ) =ᵐ[μ] fun x => ⨆ i, |u.entry i x - v.entry i x| := by
  let w : DLSProbeRow p μ := ⟨fun i => u.entry i - v.entry i, u.envelope + v.envelope,
    fun i => (diff_le _ _).trans (add_le_add (u.entry_le i) (v.entry_le i))⟩
  filter_upwards [w.envelope_ae,ae_all_iff.mpr fun i => Lp.coeFn_sub (u.entry i) (v.entry i)]
    with x hx hx'
  refine hx.trans (congrArg iSup (funext fun i => congrArg abs (hx' i)))

variable [Fact (1 ≤ p)]

instance : MetricSpace (DLSProbeRow p μ) where
  dist u v := ‖u.gap v‖
  dist_self u := norm_eq_zero.mpr (le_antisymm
    (u.gap_le u (fun i => by simp)) (u.gap_nonneg u))
  dist_comm u v := congrArg norm (gap_comm u v)
  dist_triangle u v w := by
    apply le_trans _ (norm_add_le _ _)
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (gap_nonneg _ _)]
    exact (gap_triangle u v w).trans (le_abs_self _)
  eq_of_dist_eq_zero := by
    intro u v h
    apply DLSProbeRow.ext
    funext i
    have hh := (u.entry_sub_le v i).trans_eq (norm_eq_zero.mp h)
    rw [abs_le',neg_sub] at hh
    exact le_antisymm (sub_nonpos.mp hh.1) (sub_nonpos.mp hh.2)

theorem dist_eq (u v : DLSProbeRow p μ) : dist u v = ‖u.gap v‖ := rfl

theorem entry_lipschitz (i : ℕ) :
    LipschitzWith 1 (fun u : DLSProbeRow p μ => u.entry i) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq,dist_eq_norm]
  exact norm_le_norm_of_abs_le_abs ((u.entry_sub_le v i).trans (le_abs_self _))

theorem gap_lipschitz (w : DLSProbeRow p μ) :
    LipschitzWith 1 (fun u : DLSProbeRow p μ => u.gap w) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul,dist_eq,dist_eq_norm]
  apply norm_le_norm_of_abs_le_abs
  apply le_trans _ (le_abs_self _)
  rw [abs_le',neg_sub]
  refine ⟨sub_le_iff_le_add.mpr (gap_triangle _ _ _),?_⟩
  rw [gap_comm u v]
  exact sub_le_iff_le_add.mpr (gap_triangle _ _ _)

/-- Completeness of the mixed Lᵖ(ℓ∞) distance. For a Cauchy sequence,
the gaps to each fixed row converge in scalar Lᵖ. Their limits
simultaneously control all scalar coordinate differences. -/
instance : CompleteSpace (DLSProbeRow p μ) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose f hf using fun i => cauchySeq_tendsto_of_complete ((entry_lipschitz i).cauchySeq_comp hu)
  choose b hb using fun n => cauchySeq_tendsto_of_complete ((gap_lipschitz (u n)).cauchySeq_comp hu)
  have hd (n i : ℕ) : |f i - (u n).entry i| ≤ b n := by
    have ht := (hf i).sub_const ((u n).entry i)
    rw [abs_le']
    exact ⟨le_of_tendsto_of_tendsto' ht (hb n) (fun k =>
      (abs_le'.mp ((u k).entry_sub_le (u n) i)).1),
      le_of_tendsto_of_tendsto' ht.neg (hb n) (fun k =>
        (abs_le'.mp ((u k).entry_sub_le (u n) i)).2)⟩
  have hmaj (i : ℕ) : |f i| ≤ b 0 + (u 0).envelope := by
    rw [← sub_add_cancel (f i) ((u 0).entry i)]
    exact (abs_add_le _ _).trans (add_le_add (hd 0 i) ((u 0).entry_le i))
  let v : DLSProbeRow p μ := ⟨f,_,hmaj⟩
  refine ⟨v,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hbn : ‖b n‖ ≤ ε/2 := by
    apply le_of_tendsto (hb n).norm
    filter_upwards [eventually_ge_atTop N] with k hk using (hN k hk n hn).le
  rw [dist_comm,dist_eq]
  exact lt_of_le_of_lt (norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg (v.gap_nonneg (u n))).trans_le
      ((v.gap_le (u n) (hd n)).trans (le_abs_self _)))) (hbn.trans_lt (half_lt_self hε))

end DLSProbeRow
end LeanGeometry.QValued
