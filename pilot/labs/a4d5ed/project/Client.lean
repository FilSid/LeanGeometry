module

import Transfer
import Mathlib.Util.AssertNoSorry

/-! Transfer at the full type, for separated enlargements and in dimension zero. -/

open Filter LeanGeometry.GMT MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TransferClient

theorem full :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
      MeasurableSet N → MeasurableSet M → N ⊆ M →
      (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
      HasUnitTangentAt N x P →
      Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
        (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
      HasUnitTangentAt M x P :=
  @hasUnitTangentAt_of_subset_of_tendsto_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem separated {m : ℕ} (P : OpenGA.Grassmannian E m) {x : E} (hx : x ∈ P.plane)
    (D : Set E) (hD : MeasurableSet D) (hne : D.Nonempty)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ D, ∀ z ∈ P.plane, d ≤ dist y z) :
    (P.plane : Set E) ⊂ (P.plane : Set E) ∪ D ∧
      HasUnitTangentAt ((P.plane : Set E) ∪ D) x P := by
  constructor
  · obtain ⟨y, hy⟩ := hne
    refine (Set.ssubset_iff_of_subset subset_union_left).mpr ⟨y, Or.inr hy, fun h ↦ ?_⟩
    exact (hd.trans_le (hsep y hy y h)).ne (dist_self y).symm
  have hplane := hasUnitTangentAt_plane (P := P) hx
  have hP : MeasurableSet (P.plane : Set E) := P.plane.isClosed_of_finiteDimensional.measurableSet
  have hnear {y : E} (hy : y ∈ (P.plane : Set E) ∪ D) (hxy : dist y x < d) :
      y ∈ P.plane := hy.resolve_right fun h ↦ (hsep y h x hx).not_gt hxy
  refine hasUnitTangentAt_of_subset_of_tendsto_zero hP (hP.union hD) subset_union_left
    ?_ hplane ?_
  · obtain ⟨s, hs, hμ⟩ := hplane.2.1
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (ball_mem_nhds x hd))
    refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
    have hb : ((μHE[m] : Measure E).restrict (P.plane : Set E)) (ball x r) < ⊤ :=
      (measure_mono (hrs.trans inter_subset_left)).trans_lt hμ
    rw [Measure.restrict_apply measurableSet_ball] at hb ⊢
    refine (measure_mono ?_).trans_lt hb
    exact fun y hy ↦ ⟨hy.1, hnear hy.2 (mem_ball.mp (hrs hy.1).2)⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)]
      with r (hr : r < d)
    have he : (((P.plane : Set E) ∪ D) \ (P.plane : Set E)) ∩ ball x r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun y hy ↦ hy.1.2 (hnear hy.1.1 ((mem_ball.mp hy.2).trans hr))
    rw [he, measure_empty, ENNReal.zero_div]

theorem dimension_zero {N M : Set E} {x : E} {P : OpenGA.Grassmannian E 0}
    (hN : MeasurableSet N) (hM : MeasurableSet M) (hNM : N ⊆ M)
    (hfin : ∃ s ∈ 𝓝 x, ((μHE[0] : Measure E).restrict M) s < ⊤)
    (ht : HasUnitTangentAt N x P)
    (hgap : Tendsto (fun r : ℝ ↦ (μHE[0] : Measure E) ((M \ N) ∩ ball x r))
      (𝓝[>] 0) (𝓝 0)) :
    HasUnitTangentAt M x P := by
  apply hasUnitTangentAt_of_subset_of_tendsto_zero hN hM hNM hfin ht
  simpa only [pow_zero, div_one] using hgap

theorem two_points (P : OpenGA.Grassmannian E 0) {y : E} (hy : y ≠ 0) :
    HasUnitTangentAt ({0} ∪ {y} : Set E) 0 P := by
  have hp : P.plane = ⊥ := Submodule.finrank_eq_zero.mp P.finrank_plane
  have h := separated P P.plane.zero_mem {y} (measurableSet_singleton y)
    (Set.singleton_nonempty y) (dist_pos.mpr hy) (by
      rintro z (rfl : z = y) w hw
      rw [hp, Submodule.mem_bot] at hw
      exact le_of_eq (by rw [hw]))
  simpa only [hp, Submodule.bot_coe] using h.2

end TransferClient

assert_no_sorry LeanGeometry.GMT.eventually_norm_sub_setIntegral_le_of_subset
assert_no_sorry LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
assert_no_sorry TransferClient.full
assert_no_sorry TransferClient.separated
assert_no_sorry TransferClient.dimension_zero
assert_no_sorry TransferClient.two_points

#print axioms LeanGeometry.GMT.eventually_norm_sub_setIntegral_le_of_subset
#print axioms LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
#print axioms TransferClient.full
#print axioms TransferClient.separated
#print axioms TransferClient.dimension_zero
#print axioms TransferClient.two_points
