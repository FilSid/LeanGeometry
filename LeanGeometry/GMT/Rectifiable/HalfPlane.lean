module

public import LeanGeometry.GMT.Density.Basic
public import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A cone obstruction to flat blow-ups

A half-plane lies entirely in its supporting plane, so every cone about that plane
captures it. At the edge, however, its blow-up misses half of the proposed limit.
-/

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}

/-- The closed half of a plane selected by the direction `v`. -/
@[expose] public def halfPlane (P : OpenGA.Grassmannian E m) (v : E) : Set E :=
  {y | y ∈ P.plane ∧ 0 ≤ ⟪y, v⟫_ℝ}

public theorem isClosed_halfPlane (P : OpenGA.Grassmannian E m) (v : E) :
    IsClosed (halfPlane P v) :=
  P.plane.isClosed_of_finiteDimensional.inter
    (isClosed_le (f := fun _ : E ↦ (0 : ℝ)) (g := fun y ↦ ⟪y, v⟫_ℝ)
      continuous_const (continuous_id.inner continuous_const))

/-- The set outside any positive aperture cone about the supporting plane is empty. -/
public theorem halfPlane_outsideCone_eq_empty (P : OpenGA.Grassmannian E m) (v : E)
    {ε : ℝ} (hε : 0 < ε) :
    {y ∈ halfPlane P v | ε * ‖y‖ < ‖y - P.projection y‖} = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro y ⟨hy, h⟩
  rw [(P.projection_eq_self_iff y).mpr hy.1, sub_self, norm_zero] at h
  exact (mul_nonneg hε.le (norm_nonneg y)).not_gt h

variable [MeasurableSpace E] [BorelSpace E] {P Q : OpenGA.Grassmannian E m}
    {μ : Measure E} {x v : E} {θ : ℝ}

/-- If all positive rescalings lie in a closed set, it contains the entire limit plane. -/
public theorem HasFlatTangentAt.plane_subset (h : HasFlatTangentAt μ x P θ)
    {s : Set E} (hs : IsClosed s)
    (hc : ∀ᵐ y ∂μ, ∀ t : ℝ, 0 < t → t • (y - x) ∈ s) :
    (P.plane : Set E) ⊆ s := by
  intro y hy
  by_contra hys
  obtain ⟨f, hf, hz, hcompact, hn⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := y)) hs (disjoint_singleton_left.mpr hys)
  let φ : C_c(E, ℝ) := ⟨f, hcompact⟩
  have hpos := setIntegral_plane_pos (P := P) hy φ (fun z ↦ (hn z).1) (hf (mem_singleton _))
  apply (mul_pos h.1 hpos).ne'
  apply tendsto_nhds_unique (h.2.2 φ)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  symm
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards [hc] with z hzc
  exact hz (hzc r⁻¹ (inv_pos.mpr hr))

/-- At the origin the closed half-plane has no flat tangent of any positive
multiplicity, even if a different plane of the same dimension is proposed. -/
public theorem not_hasFlatTangentAt_halfPlane (hv : v ∈ P.plane) (hne : v ≠ 0) :
    ¬ HasFlatTangentAt ((μHE[m] : Measure E).restrict (halfPlane P v)) 0 Q θ := by
  intro h
  have hs := isClosed_halfPlane P v
  have hsub : (Q.plane : Set E) ⊆ halfPlane P v := by
    apply h.plane_subset hs
    filter_upwards [ae_restrict_mem hs.measurableSet] with y hy
    intro t ht
    rw [sub_zero]
    exact ⟨P.plane.smul_mem t hy.1, by
      rw [real_inner_smul_left]
      exact mul_nonneg ht.le hy.2⟩
  have hle : Q.plane ≤ P.plane := fun _ hy ↦ (hsub hy).1
  have heq := Submodule.eq_of_le_of_finrank_eq hle (Q.finrank_plane.trans P.finrank_plane.symm)
  have hneg := (hsub (show -v ∈ Q.plane by rw [heq]; exact P.plane.neg_mem hv)).2
  rw [inner_neg_left] at hneg
  exact (real_inner_self_pos.mpr hne).not_ge (neg_nonneg.mp hneg)

private theorem double_volume_halfBall (v : E) (hne : v ≠ 0) (r : ℝ) :
    2 * volume {y ∈ ball (0 : E) r | 0 ≤ ⟪y, v⟫_ℝ} = volume (ball (0 : E) r) := by
  let D := {y ∈ ball (0 : E) r | 0 ≤ ⟪y, v⟫_ℝ}
  have hm : MeasurableSet D :=
    measurableSet_ball.inter (isClosed_le (f := fun _ : E ↦ (0 : ℝ)) (g := fun y ↦ ⟪y, v⟫_ℝ)
      continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hun : D ∪ Neg.neg ⁻¹' D = ball (0 : E) r := by
    ext y
    simp only [D, mem_union, mem_preimage, mem_ofPred_eq, mem_ball, dist_zero_right, norm_neg,
      inner_neg_left, neg_nonneg, ← and_or_left, le_total, and_true]
  have hker : LinearMap.ker (innerSL ℝ v).toLinearMap ≠ ⊤ := by
    intro h
    have hmem : v ∈ LinearMap.ker (innerSL ℝ v).toLinearMap := by rw [h]; exact Submodule.mem_top
    exact (real_inner_self_pos.mpr hne).ne' hmem
  have hnull : volume (D ∩ Neg.neg ⁻¹' D) = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker)
    rintro y ⟨⟨_, h⟩, _, h'⟩
    change 0 ≤ ⟪-y, v⟫_ℝ at h'
    rw [inner_neg_left] at h'
    change ⟪v, y⟫_ℝ = 0
    rw [real_inner_comm]
    exact le_antisymm (neg_nonneg.mp h') h
  have h := measure_union_add_inter (μ := volume) D (measurable_neg hm)
  rw [hun, hnull, add_zero, Measure.measure_preimage_neg] at h
  rw [two_mul]
  exact h.symm

/-- The half-plane has density one half at the origin. This shows that positive lower
and finite upper density together with the cone condition still allow an edge. -/
public theorem hasDensityAt_halfPlane (hv : v ∈ P.plane) (hne : v ≠ 0) :
    HasDensityAt m ((μHE[m] : Measure E).restrict (halfPlane P v)) 0 (1 / 2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hball := Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin m)) hr'
  rw [finrank_euclideanSpace_fin, mul_comm] at hball
  symm
  rw [massRatio, ← hball, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
    (measure_ball_pos volume _ hr').ne' measure_ball_lt_top.ne, mul_one]
  have hs : halfPlane P v ⊆ (P.plane : Set E) := fun _ hx ↦ hx.1
  rw [← Measure.restrict_restrict_of_subset hs, restrict_plane_eq_map_volume,
    Measure.restrict_apply measurableSet_ball, Measure.map_apply measurable_subtype_coe
       (measurableSet_ball.inter (isClosed_halfPlane P v).measurableSet)]
  have hpre : (Subtype.val : P.plane → E) ⁻¹' (ball 0 r ∩ halfPlane P v) =
      {y ∈ ball (0 : P.plane) r | 0 ≤ ⟪y, (⟨v, hv⟩ : P.plane)⟫_ℝ} := by
    ext y
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, y.property, h.2⟩⟩
  rw [hpre, double_volume_halfBall _ (fun h ↦ hne (congrArg Subtype.val h))]
  let e := ((stdOrthonormalBasis ℝ P.plane).reindex (finCongr P.finrank_plane)).repr
  have h := e.measurePreserving.measure_preimage
    (measurableSet_ball (x := 0) (ε := r)).nullMeasurableSet
  rw [e.preimage_ball, map_zero] at h
  exact h

end LeanGeometry.GMT
