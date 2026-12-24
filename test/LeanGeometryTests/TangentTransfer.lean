module

import LeanGeometry.GMT.Rectifiable.TangentTransfer
import LeanGeometry.GMT.Rectifiable.Density
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Util.AssertNoSorry

/-! Pointwise transfer, the closed-ball chart estimate, and the sharp order of the error. -/

open Filter LeanGeometry.GMT MeasureTheory Metric Set Topology
open scoped ENNReal

namespace TransferClient

-- Preserve the complete pointwise statement independently of the chart application.
example : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m},
    MeasurableSet N → MeasurableSet M → N ⊆ M →
    (∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤) →
    HasUnitTangentAt N x P →
    Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0) →
    HasUnitTangentAt M x P :=
  @HasUnitTangentAt.of_subset_of_tendsto_sdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Nothing is assumed about the area of D away from x.
theorem separated {m : ℕ} {N D : Set E} {x : E} {P : OpenGA.Grassmannian E m}
    (hN : MeasurableSet N) (ht : HasUnitTangentAt N x P)
    (hD : MeasurableSet D) {d : ℝ} (hd : 0 < d) (hsep : ∀ y ∈ D, d ≤ dist y x) :
    HasUnitTangentAt (N ∪ D) x P := by
  have hnear {y : E} (hy : y ∈ N ∪ D) (hxy : dist y x < d) :
      y ∈ N := hy.resolve_right fun h ↦ (hsep y h).not_gt hxy
  refine HasUnitTangentAt.of_subset_of_tendsto_sdiff hN (hN.union hD) subset_union_left
    ?_ ht ?_
  · obtain ⟨s, hs, hμ⟩ := ht.2.1
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (ball_mem_nhds x hd))
    refine ⟨ball x r, ball_mem_nhds x hr, ?_⟩
    have hb : ((μHE[m] : Measure E).restrict N) (ball x r) < ⊤ :=
      (measure_mono (hrs.trans inter_subset_left)).trans_lt hμ
    rw [Measure.restrict_apply measurableSet_ball] at hb ⊢
    refine (measure_mono ?_).trans_lt hb
    exact fun y hy ↦ ⟨hy.1, hnear hy.2 (mem_ball.mp (hrs hy.1).2)⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)]
      with r (hr : r < d)
    have he : ((N ∪ D) \ N) ∩ ball x r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun y hy ↦ hy.1.2 (hnear hy.1.1 ((mem_ball.mp hy.2).trans hr))
    rw [he, measure_empty, ENNReal.zero_div]

-- Counting measure on the added ray is infinite on every neighbourhood
-- of 2, but the isolated origin still has a unit zero-plane.
theorem isolated_zero : ∃ P : OpenGA.Grassmannian ℝ 0, HasUnitTangentAt ({0} ∪ Ici 1) 0 P := by
  let P : OpenGA.Grassmannian ℝ 0 := ⟨⊥, by simp⟩
  have ht : HasUnitTangentAt ({0} : Set ℝ) 0 P := hasUnitTangentAt_plane P.plane.zero_mem
  refine ⟨P, separated (measurableSet_singleton _) ht measurableSet_Ici one_pos ?_⟩
  intro y hy
  rw [dist_zero_right, Real.norm_eq_abs]
  exact le_trans hy (le_abs_self y)

-- The base point need not belong to either carrier.
theorem punctured (P : OpenGA.Grassmannian E 1) {y : E} (hy : y ∉ P.plane) :
    let N := (P.plane : Set E) \ {0}
    N ⊂ N ∪ {y} ∧ 0 ∉ N ∪ {y} ∧ HasUnitTangentAt (N ∪ {y}) 0 P := by
  intro N
  have hy' : y ≠ 0 := fun h ↦ hy (h.symm ▸ P.plane.zero_mem)
  have he : N =ᵐ[(μHE[1] : Measure E)] (P.plane : Set E) := by
    have hz := (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.zero_lt_succ 0)
      ({0} : Set E)).resolve_right (by simp)
    have hae : ∀ᵐ z ∂(μHE[1] : Measure E), z ≠ 0 := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [hae] with z hz'
    simp [N, hz']
  have ht : HasUnitTangentAt N 0 P := by
    rw [HasUnitTangentAt, Measure.restrict_congr_set he]
    exact hasUnitTangentAt_plane P.plane.zero_mem
  refine ⟨(ssubset_iff_of_subset subset_union_left).mpr
    ⟨y, Or.inr rfl, fun h ↦ hy h.1⟩, by simp [N, hy'.symm], ?_⟩
  exact separated (P.plane.isClosed_of_finiteDimensional.measurableSet.diff
    (measurableSet_singleton 0)) ht (measurableSet_singleton y) (dist_pos.mpr hy')
      (by rintro z (rfl : z = y); exact le_rfl)

-- Transfer from a Borel chart piece at almost every point where it already
-- has a unit tangent. The upstream density estimate uses *closed* balls.
theorem ae_transfer_on_piece {N M : Set E} {m : ℕ} (hN : MeasurableSet N) (hM : MeasurableSet M)
    (hNM : N ⊆ M) [IsLocallyFiniteMeasure ((μHE[m] : Measure E).restrict M)] :
    ∀ᵐ x ∂(μHE[m] : Measure E), x ∈ N → ∀ P : OpenGA.Grassmannian E m,
      HasUnitTangentAt N x P → HasUnitTangentAt M x P ∧
        HasDensityAt m (μHE[m].restrict M) x 1 := by
  have : IsLocallyFiniteMeasure ((μHE[m] : Measure E).restrict (M \ N)) := by
    rw [Set.sdiff_eq, inter_comm, ← Measure.restrict_restrict hN.compl]
    infer_instance
  filter_upwards
    [TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
      m (hM.diff hN).nullMeasurableSet] with x hx
  intro hxn P ht
  suffices h : HasUnitTangentAt M x P from ⟨h, h.hasDensityAt⟩
  refine ht.of_subset_of_tendsto_sdiff hN hM hNM (Measure.finiteAt_nhds _ x) ?_
  let V := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hv : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  have hl := ENNReal.Tendsto.mul_const (hx (fun h ↦ h.2 hxn)) (Or.inr hV)
  rw [zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Measure.addHaar_closedBall volume _ hr.le, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow hr.le, ENNReal.div_mul _ (Or.inr hv) (Or.inr hV),
    ENNReal.mul_div_cancel_right hv hV]
  exact ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ ball_subset_closedBall)) _

variable {P Q : OpenGA.Grassmannian E 1}

/-- The added length is exactly twice the radius. The larger carrier has density
two, so replacing little-o by big-O cannot preserve the unit tangent. -/
theorem crossing_lines (h : Disjoint P.plane Q.plane) :
    let N : Set E := P.plane
    let M := N ∪ (Q.plane : Set E)
    HasUnitTangentAt N 0 P ∧
    (∃ s ∈ 𝓝 (0 : E), (μHE[1].restrict M) s < ⊤) ∧
    (∀ r > (0 : ℝ), μHE[1] ((M \ N) ∩ ball 0 r) = ENNReal.ofReal (2 * r)) ∧
    HasDensityAt 1 (μHE[1].restrict M) 0 2 ∧
    ∀ R : OpenGA.Grassmannian E 1, ¬ HasUnitTangentAt M 0 R := by
  intro N M
  have hP := hasUnitTangentAt_plane (P := P) P.plane.zero_mem
  have hQ := hasUnitTangentAt_plane (P := Q) Q.plane.zero_mem
  have hd : AEDisjoint μHE[1] N (Q.plane : Set E) := by
    unfold AEDisjoint N
    rw [← Submodule.coe_inf, h.eq_bot, Submodule.bot_coe]
    exact (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.zero_lt_succ 0)
      ({0} : Set E)).resolve_right (by simp)
  have hu := Measure.restrict_union₀ hd
    Q.plane.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet
  have htwo : HasDensityAt 1 (μHE[1].restrict M) 0 2 := by
    have h₁ := hP.hasDensityAt
    have h₂ := hQ.hasDensityAt
    unfold HasDensityAt at h₁ h₂ ⊢
    unfold M
    rw [hu, ← one_add_one_eq_two]
    exact (h₁.add h₂).congr fun r ↦ by
      simp only [massRatio, add_apply, ENNReal.add_div, N]
  refine ⟨hP, ?_, ?_, htwo, fun R ht ↦ ?_⟩
  · obtain ⟨s, hs, hsf⟩ := hP.2.1
    obtain ⟨t, ht, htf⟩ := hQ.2.1
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    unfold M
    rw [hu, add_apply]
    exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hsf,
      (measure_mono inter_subset_right).trans_lt htf⟩
  · intro r _
    have hei : Isometry (Subtype.val : Q.plane → E) := isometry_subtype_coe
    let e : Q.plane ≃ₗᵢ[ℝ] ℝ :=
      (stdOrthonormalBasis ℝ Q.plane).equiv (stdOrthonormalBasis ℝ ℝ)
        (finCongr (by rw [Q.finrank_plane, Module.finrank_self]))
    have H := e.measurePreserving.measure_preimage
      (measurableSet_ball (x := e 0) (ε := r)).nullMeasurableSet
    rw [e.isometry.preimage_ball, Real.volume_ball] at H
    unfold M
    rw [union_sdiff_left, Set.sdiff_inter_right_comm, measure_sdiff_null', inter_comm,
      ← Measure.restrict_apply measurableSet_ball, restrict_plane_eq_map_volume,
      Measure.map_apply measurable_subtype_coe measurableSet_ball]
    · exact (congrArg volume (hei.preimage_ball 0 r)).trans H
    · exact measure_mono_null (inter_subset_inter_left N inter_subset_left) hd.symm
  · have heq := tendsto_nhds_unique htwo ht.hasDensityAt
    norm_num at heq

-- Start with the real axis. Add i alone, then compare with adding the whole imaginary axis.
theorem axes :
    ∃ P Q : OpenGA.Grassmannian ℂ 1,
      HasUnitTangentAt (((P.plane : Set ℂ) \ {0}) ∪ {Complex.I}) 0 P ∧
      ∀ R : OpenGA.Grassmannian ℂ 1,
        ¬ HasUnitTangentAt ((P.plane : Set ℂ) ∪ (Q.plane : Set ℂ)) 0 R := by
  let P : OpenGA.Grassmannian ℂ 1 :=
    ⟨Submodule.span ℝ ({1} : Set ℂ), finrank_span_singleton (K := ℝ) one_ne_zero⟩
  let Q : OpenGA.Grassmannian ℂ 1 :=
    ⟨Submodule.span ℝ {Complex.I}, finrank_span_singleton (K := ℝ) Complex.I_ne_zero⟩
  have hoff : Complex.I ∉ P.plane := by
    change Complex.I ∉ Submodule.span ℝ ({1} : Set ℂ)
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have hi := congrArg Complex.im ht
    simp [Complex.real_smul] at hi
  have hd : Disjoint P.plane Q.plane :=
    Submodule.disjoint_span_singleton.mpr (fun h ↦ (hoff h).elim)
  exact ⟨P, Q, (punctured P hoff).2.2, (crossing_lines (P := P) (Q := Q) hd).2.2.2.2⟩

assert_no_sorry isolated_zero
assert_no_sorry ae_transfer_on_piece
assert_no_sorry axes
assert_no_sorry LeanGeometry.GMT.HasUnitTangentAt.of_subset_of_tendsto_sdiff
assert_no_sorry separated
assert_no_sorry crossing_lines

end TransferClient
