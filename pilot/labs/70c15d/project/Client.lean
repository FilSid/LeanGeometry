module

import Transfer
import Mathlib.Util.AssertNoSorry

open Filter LeanGeometry.GMT MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TransferTests

theorem fullType {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m} :
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P :=
  HasUnitTangentAt.of_subset_of_tendsto_sdiff

/-- A strict enlargement by any nonempty Borel set separated from the whole plane. -/
theorem planeUnionSeparated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (P : OpenGA.Grassmannian E m) {x : E} (hx : x ∈ P.plane)
    {S : Set E} (hS : MeasurableSet S) (hne : S.Nonempty)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ S, ∀ p ∈ P.plane, d ≤ dist y p) :
    (P.plane : Set E) ⊂ (P.plane : Set E) ∪ S ∧
      HasUnitTangentAt ((P.plane : Set E) ∪ S) x P := by
  constructor
  · obtain ⟨y, hy⟩ := hne
    refine ssubset_union_left_iff.mpr fun h ↦ ?_
    have he := hsep y hy y (h hy)
    rw [dist_self] at he
    exact hd.not_ge he
  have hN := P.plane.isClosed_of_finiteDimensional.measurableSet
  have ht := hasUnitTangentAt_plane (P := P) hx
  have hlocal {y : E} (hy : y ∈ ball x d) (hyM : y ∈ (P.plane : Set E) ∪ S) :
      y ∈ P.plane :=
    hyM.resolve_right fun h ↦ (not_lt.mpr (hsep y h x hx)) (mem_ball.mp hy)
  refine HasUnitTangentAt.of_subset_of_tendsto_sdiff hN (hN.union hS) subset_union_left
    ?_ ht ?_
  · obtain ⟨s, hs, hfin⟩ := ht.2.1
    refine ⟨s ∩ ball x d, inter_mem hs (ball_mem_nhds x hd), ?_⟩
    rw [Measure.restrict_apply' (hN.union hS)]
    rw [Measure.restrict_apply' hN] at hfin
    refine lt_of_le_of_lt (measure_mono ?_) hfin
    intro y hy
    exact ⟨hy.1.1, hlocal hy.1.2 hy.2⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)]
      with r (hr : r < d)
    have he : (((P.plane : Set E) ∪ S) \ P.plane) ∩ ball x r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact hy.1.2 (hlocal (ball_subset_ball hr.le hy.2) hy.1.1)
    rw [he, measure_empty, ENNReal.zero_div]

/-- A zero-plane with one added point, using the transfer at m = 0. -/
theorem twoPoints : HasUnitTangentAt ({0} ∪ {1} : Set ℝ) 0
    (⟨⊥, by simp⟩ : OpenGA.Grassmannian ℝ 0) := by
  let P : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  have he : (P.plane : Set ℝ) = {0} := by
    ext y
    change y ∈ (⊥ : Submodule ℝ ℝ) ↔ y = 0
    simp
  rw [← he]
  refine (planeUnionSeparated P P.plane.zero_mem (S := {1}) (measurableSet_singleton 1)
    (singleton_nonempty _) zero_lt_one ?_).2
  intro y hy p hp
  have hp' : p ∈ (P.plane : Set ℝ) := hp
  rw [he, mem_singleton_iff] at hp'
  rw [mem_singleton_iff] at hy
  simp [hp', hy]

assert_no_sorry eventually_norm_sub_rescaled_integral_le
assert_no_sorry HasUnitTangentAt.of_subset_of_tendsto_sdiff
assert_no_sorry fullType
assert_no_sorry planeUnionSeparated
assert_no_sorry twoPoints

#print axioms eventually_norm_sub_rescaled_integral_le
#print axioms HasUnitTangentAt.of_subset_of_tendsto_sdiff
#print axioms fullType
#print axioms planeUnionSeparated
#print axioms twoPoints

end TransferTests
