module

public import LeanGeometry.GMT.QValued.DLSApproxOpen
public import LeanGeometry.GMT.QValued.DLSRademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Full-density restrictions and uniqueness of differentials -/

public section
noncomputable section
namespace LeanGeometry.QValued
open MeasureTheory Filter Metric Set Topology Asymptotics
open scoped ENNReal NNReal Pointwise
attribute [local instance] matchingMetric

variable {m n Q : ℕ} {S T : Set (Source m)} {x : Source m}

/-- A measurable set containing x with density one at x, as in DLS 2.6. -/
@[expose] def DLSDensityOne (S : Set (Source m)) (x : Source m) : Prop :=
  MeasurableSet S ∧ x ∈ S ∧ Tendsto
    (fun r : ℝ => volume (S ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)

theorem dls_ae_density_one (hs : MeasurableSet S) :
    ∀ᵐ x ∂volume, x ∈ S → DLSDensityOne S x := by
  apply (ae_restrict_iff' hs).mp
  filter_upwards [ae_restrict_mem hs,
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1] with x hx h
  exact ⟨hs,hx,h (fun _ => x) id tendsto_id
    (by filter_upwards [self_mem_nhdsWithin] with r hr using by simpa using (le_of_lt hr))⟩

private theorem complement_ratio (hs : MeasurableSet S) {r : ℝ} (hr : 0 < r) :
    1 - volume (S ∩ closedBall x r) / volume (closedBall x r) =
      volume (Sᶜ ∩ closedBall x r) / volume (closedBall x r) := by
  have ht := measure_closedBall_lt_top (μ := volume) (x := x) (r := r)
  have h0 := (measure_closedBall_pos volume x hr).ne'
  refine ENNReal.sub_eq_of_eq_add_rev
    (ENNReal.div_ne_top (ne_top_of_le_ne_top ht.ne (measure_mono inter_subset_right)) h0) ?_
  rw [← ENNReal.add_div,inter_comm S,inter_comm Sᶜ,← sdiff_eq,
    measure_inter_add_sdiff _ hs,ENNReal.div_self h0 ht.ne]

theorem dls_density_one_iff (hs : MeasurableSet S) (hx : x ∈ S) :
    DLSDensityOne S x ↔ Tendsto
      (fun r : ℝ => volume (Sᶜ ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h.2.2
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr using complement_ratio (x := x) hs hr
  · intro h
    refine ⟨hs,hx,?_⟩
    have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h
      (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [compl_compl] using complement_ratio (x := x) hs.compl (r := r) hr

theorem DLSDensityOne.inter (hs : DLSDensityOne S x) (ht : DLSDensityOne T x) :
    DLSDensityOne (S ∩ T) x := by
  apply (dls_density_one_iff (hs.1.inter ht.1) ⟨hs.2.1,ht.2.1⟩).mpr
  have hh := ((dls_density_one_iff hs.1 hs.2.1).mp hs).add
    ((dls_density_one_iff ht.1 ht.2.1).mp ht)
  rw [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) (fun r => ?_)
  rw [compl_inter,union_inter_distrib_right,← ENNReal.add_div]
  exact ENNReal.div_le_div_right (measure_union_le _ _) _

/-- All directions belong to the tangent cone at a point of full density. -/
theorem DLSDensityOne.uniqueDiff (hs : DLSDensityOne S x) : UniqueDiffWithinAt ℝ S x := by
  rw [uniqueDiffWithinAt_iff]
  refine ⟨fun z => subset_closure (Submodule.subset_span ?_),subset_closure hs.2.1⟩
  have H (ε : ℝ) (hε : 0 < ε) : ∃ (r : ℝ) (a : Source m), 0 < r ∧ r < ε ∧
      dist a z ≤ ε ∧ x + r • a ∈ S := by
    have h := Measure.eventually_nonempty_inter_smul_of_density_one volume S x hs.2.2
      (closedBall z ε) measurableSet_closedBall (measure_closedBall_pos volume z hε).ne'
    obtain ⟨r,⟨y,hy,hy'⟩,hr⟩ := (h.and (Ioo_mem_nhdsGT hε)).exists
    simp only [mem_smul_set,image_add_left,mem_preimage,singleton_add] at hy'
    obtain ⟨a,ha,hea⟩ := hy'
    exact ⟨r,a,hr.1,hr.2,mem_closedBall.mp ha,by rw [hea,add_neg_cancel_left]; exact hy⟩
  choose! r a hr hr' ha hs' using H
  have h0 : Tendsto r (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nhdsWithin_le_nhds
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hr _ hε).le)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hr' _ hε).le)
  have ha' : Tendsto a (𝓝[>] 0) (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nhdsWithin_le_nhds
      (Eventually.of_forall fun _ => dist_nonneg)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using ha _ hε)
  refine mem_tangentConeAt_of_seq (𝓝[>] (0:ℝ)) (fun ε => (r ε)⁻¹)
    (fun ε => r ε • a ε) (by simpa using h0.smul ha') ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hs' _ hε
  apply ha'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (inv_smul_smul₀ (hr _ hε).ne' _).symm

end LeanGeometry.QValued
