module

public import LeanGeometry.GMT.QValued.DLSIntrinsicMetricRow

/-! # Finite measurable partitions in DLS (4.5)

A measurable function with finite range chooses one probe on each piece of a
finite measurable partition. Take the Lᵖ norm of the assembled function. This
accounts for the p-th powers in the finite-exponent formula and works unchanged
for p = ∞. Direct addition of the norms on the pieces fails even for p = 2.
-/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}

/-- A finite measurable partition whose cells carry natural-number labels. -/
abbrev DLSProbeSelector (X : Type*) [MeasurableSpace X] :=
  {s : X → ℕ // Measurable s ∧ (range s).Finite}

private theorem select_max {f : ℕ → X → ℝ} (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    ∃ s : DLSProbeSelector X, ∀ x, ∀ i ≤ n, f i x ≤ f (s.val x) x := by
  classical
  let P (x : X) (k : ℕ) := ∀ i ≤ n, f i x ≤ f k x
  let s (x : X) := Nat.findGreatest (P x) n
  have hs : Measurable s := by
    apply measurable_findGreatest
    intro k _
    simp only [P, ofPred_forall]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (hf i) (hf k))
  have hfin : (range s).Finite :=
    (finite_Iic n).subset (range_subset_iff.mpr (fun _ => Nat.findGreatest_le n))
  refine ⟨⟨s, hs, hfin⟩, fun x => ?_⟩
  obtain ⟨k,hk,hm⟩ := (Finset.range (n+1)).exists_max_image (fun i => f i x)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  exact Nat.findGreatest_spec (P := P x) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    (fun i hi => hm i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem selected_ae {f : ℕ → X → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (s : DLSProbeSelector X) : AEStronglyMeasurable (fun x => f (s.val x) x) μ := by
  have hm : Measurable (fun y : X × ℕ => (hf y.2).mk _ y.1) :=
    measurable_from_prod_countable_left fun i => (hf i).measurable_mk
  refine (hm.comp (measurable_id.prodMk s.property.1)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun i => (hf i).ae_eq_mk] with x hx
  exact (hx (s.val x)).symm

/-- Corrected partition identity in DLS (4.5) for any countable family
of scalar functions bounded pointwise almost everywhere. -/
theorem dls_partition_eLpNorm {f : ℕ → X → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∀ᵐ x ∂μ, BddAbove (range fun i => |f i x|)) :
    eLpNorm (fun x => ⨆ i, |f i x|) p μ =
      ⨆ s : DLSProbeSelector X, eLpNorm (fun x => f (s.val x) x) p μ := by
  apply le_antisymm
  · choose s hs using select_max (fun i => (hf i).measurable_mk.norm)
    let v (n : ℕ) (x : X) := ‖f ((s n).val x) x‖
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (⨆ i, |f i x|)) := by
      filter_upwards [hb,ae_all_iff.mpr fun i => (hf i).ae_eq_mk] with x hx h
      refine tendsto_order.mpr ⟨?_,?_⟩
      · intro a ha
        obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup ha
        filter_upwards [eventually_ge_atTop i] with n hn
        simp only [v, Real.norm_eq_abs]
        exact hi.trans_le (by rw [h i,h ((s n).val x)]; exact hs n x i hn)
      · exact fun a ha => Eventually.of_forall fun n => by
          simp only [v, Real.norm_eq_abs]
          exact (le_ciSup hx _).trans_lt ha
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (selected_ae hf (s n)).norm)
      _ (AEMeasurable.iSup (fun i => (hf i).aemeasurable.norm)).aestronglyMeasurable hlim).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    rw [eLpNorm_norm _ (selected_ae hf (s n))] at hn
    exact hn.trans (le_iSup (fun t : DLSProbeSelector X =>
      eLpNorm (fun x => f (t.val x) x) p μ) (s n))
  · refine iSup_le fun s => eLpNorm_mono_ae (selected_ae hf s) ?_
    filter_upwards [hb] with x hx
    simp only [Real.norm_eq_abs]
    exact (le_ciSup hx (s.val x)).trans (le_abs_self _)

/-- Each derivative row in (4.3) satisfies the corrected partition identity. -/
theorem DLSProbeRow.gap_partition (u v : DLSProbeRow p μ) :
    eLpNorm (u.gap v : X → ℝ) p μ =
      ⨆ s : DLSProbeSelector X,
        eLpNorm (fun x => u.entry (s.val x) x - v.entry (s.val x) x) p μ := by
  rw [eLpNorm_congr_ae (u.gap_ae v)]
  apply dls_partition_eLpNorm (f := fun i x => u.entry i x - v.entry i x)
    (fun i => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
  filter_upwards [u.entry_sub_le_ae v] with x hx using
    ⟨u.gap v x, forall_mem_range.mpr hx⟩

/-- Two singleton cells and a constant probe discrepancy of one. For L² the
sum on the right of the printed (4.5) already exceeds the whole norm. -/
theorem dls_partition_sum_counterexample :
    eLpNorm (fun _ : Bool => (1 : ℝ)) 2 Measure.count <
      eLpNorm (fun _ : Bool => (1 : ℝ)) 2 (Measure.count.restrict {true}) +
      eLpNorm (fun _ : Bool => (1 : ℝ)) 2 (Measure.count.restrict {false}) := by
  have h (b : Bool) : (Measure.count : Measure Bool).restrict {b} ≠ 0 := by simp
  rw [eLpNorm_const _ (by norm_num) (by simp), eLpNorm_const _ (by norm_num) (h true),
    eLpNorm_const _ (by norm_num) (h false)]
  rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]
  norm_num
  simpa using ENNReal.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (by simp)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)

end LeanGeometry.QValued
