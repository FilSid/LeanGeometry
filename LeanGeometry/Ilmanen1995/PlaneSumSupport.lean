module

public import LeanGeometry.Ilmanen1995.IntegralPlaneTangents
import Mathlib.Tactic.Positivity

/-! # Support and local growth of integer sums of marked planes -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Disk area with the center anywhere on the plane. -/
public theorem SurfacePlane.area_ball_of_mem (P : SurfacePlane E) {x : E} (hx : P.val x = x)
    {r : ℝ} (hr : 0 ≤ r) : P.area (Metric.ball x r) = ENNReal.ofReal (Real.pi*r^2) := by
  obtain ⟨L,hL,hLP⟩ := P.property
  have he : {z | P.val z = z} = range (Subtype.val : L → E) := by
    rw [Subtype.range_coe,← hLP]
    ext
    exact Submodule.starProjection_eq_self_iff
  have hi : Isometry (Subtype.val : L → E) := isometry_subtype_coe
  rw [SurfacePlane.area,he,← hi.map_euclideanHausdorffMeasure,
    Measure.map_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
  rw [← hLP,Submodule.starProjection_eq_self_iff] at hx
  exact euclideanHausdorffArea_ball_of_finrank_two hL ⟨x,hx⟩ hr

/-- The first marginal counts all marked sheets. -/
public theorem surfaceVarifoldMass_sum_markedArea
    (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ) :
    surfaceVarifoldMass (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.markedArea) =
      ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.area := by
  ext s hs
  rw [surfaceVarifoldMass,Measure.map_apply measurable_fst hs,sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro Q _
  have hf : Measurable (fun x : E ↦ (x,Q)) := measurable_id.prodMk measurable_const
  rw [smul_apply,smul_apply,SurfacePlane.markedArea,
    Measure.map_apply hf (measurable_fst hs)]
  rfl

/-- There is no cancellation of positions when marks are forgotten. -/
public theorem support_sum_plane_area (F : Finset (SurfacePlane E)) (n : SurfacePlane E → ℕ)
    (hn : ∀ Q ∈ F, 0 < n Q) :
    (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.area).support = ⋃ Q ∈ F, {x | Q.val x = x} := by
  let U := ⋃ Q ∈ F, {x | Q.val x = x}
  have hu : IsClosed U := F.finite_toSet.isClosed_biUnion (fun Q _ ↦
    isClosed_eq Q.val.continuous continuous_id)
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hu
    rw [mem_ae_iff,sum_apply]
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    rw [smul_apply,SurfacePlane.area,Measure.restrict_apply hu.measurableSet.compl]
    have he : Uᶜ ∩ {x | Q.val x = x} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      hx.1 (mem_iUnion₂.mpr ⟨Q,hQ,hx.2⟩)
    rw [he,measure_empty,smul_zero]
  · intro x hx
    obtain ⟨Q,hQ,he⟩ := mem_iUnion₂.mp hx
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    rw [sum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hQ)
    rw [smul_apply,smul_eq_mul,Q.area_ball_of_mem he hr.le]
    have hQ' := hn Q hQ
    positivity

open scoped Classical in
/-- At any center, sufficiently small disks see exactly the marks
passing through that center. This also covers all intersections. -/
public theorem eventually_ball_sum_plane_area (F : Finset (SurfacePlane E))
    (n : SurfacePlane E → ℕ) (x : E) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.area).real (Metric.ball x r) /
      (Real.pi*r^2) = ((∑ Q ∈ F with Q.val x = x, n Q : ℕ) : ℝ) := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ Q ∈ F, Q.area (Metric.ball x r) =
      if Q.val x = x then ENNReal.ofReal (Real.pi*r^2) else 0 := by
    refine F.eventually_all.mpr fun Q _ ↦ ?_
    by_cases hq : Q.val x = x
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [ite_eq_left hq,Q.area_ball_of_mem hq (le_of_lt hr)]
    · have hc : IsClosed {y | Q.val y = y} := isClosed_eq Q.val.continuous continuous_id
      obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hq
      filter_upwards [Ioo_mem_nhdsGT hd] with r hr
      rw [ite_eq_right hq,SurfacePlane.area,Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      have hdis : Disjoint (Metric.ball x r) {y | Q.val y = y} :=
        disjoint_left.mpr fun _ h ↦ hs (Metric.ball_subset_ball hr.2.le h)
      rw [hdis.inter_eq,measure_empty]
  filter_upwards [he,self_mem_nhdsWithin] with r hr hpos
  have hr' : 0 < r := hpos
  have hsum : (∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.area) (Metric.ball x r) =
      ((∑ Q ∈ F with Q.val x = x, n Q : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.pi*r^2) := by
    rw [sum_apply,Nat.cast_sum,Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [smul_apply,smul_eq_mul,hr Q hQ]
    split <;> simp
  rw [measureReal_def,hsum,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity),mul_div_cancel_right₀ _ (by positivity)]

/-- If every point in the support has at least the central lower density,
the sum consists of just one plane with its full multiplicity. -/
public theorem IsIntegralPlaneSum.eq_markedArea_of_lower_bound
    {V : Measure (SurfaceVarifoldPoint E)} {d : ℝ}
    (h : IsIntegralPlaneSum V d) (hd : 0 < d)
    (hb : ∀ x ∈ (surfaceVarifoldMass V).support, ∀ r : ℝ, 0 < r →
      d ≤ (surfaceVarifoldMass V).real (Metric.ball x r) / (Real.pi*r^2)) :
    ∃ P : SurfacePlane E, V = ENNReal.ofReal d • P.markedArea := by
  classical
  obtain ⟨F,n,hn,he,hd'⟩ := h
  have hne : F.Nonempty := by
    by_contra! hf
    simp [hf] at hd'
    exact hd.ne' hd'
  obtain ⟨P,hP⟩ := hne
  have hm : surfaceVarifoldMass V = ∑ Q ∈ F, (n Q : ℝ≥0∞) • Q.area := by
    rw [he,surfaceVarifoldMass_sum_markedArea]
  have hs : (surfaceVarifoldMass V).support = ⋃ Q ∈ F, {z | Q.val z = z} := by
    rw [hm,support_sum_plane_area F n (fun Q hQ ↦ (hn Q).mpr hQ)]
  have hfix (x : E) (hx : x ∈ (surfaceVarifoldMass V).support) : P.val x = x := by
    obtain ⟨r,hr,hb'⟩ := ((eventually_mem_set.mpr
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := (0:ℝ)))).and
        (eventually_ball_sum_plane_area F n x)).exists
    have hle := hb x hx r hr
    rw [hm,hb',hd'] at hle
    by_contra hne
    have hlt : (∑ Q ∈ F with Q.val x = x, n Q) < ∑ Q ∈ F, n Q := by
      rw [Finset.sum_filter]
      apply Finset.sum_lt_sum
      · intro Q _
        split <;> simp
      · exact ⟨P,hP,by rw [ite_eq_right hne]; exact (hn P).mpr hP⟩
    exact (Nat.cast_lt.mpr hlt).not_ge hle
  have heq : F = {P} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hP,fun Q hQ ↦ ?_⟩
    obtain ⟨L,hL,heL⟩ := Q.property
    obtain ⟨K,hK,heK⟩ := P.property
    have hLK : L ≤ K := by
      intro x hx
      rw [← Submodule.starProjection_eq_self_iff,heK]
      apply hfix
      rw [hs]
      exact mem_iUnion₂.mpr ⟨Q,hQ,heL ▸ Submodule.starProjection_eq_self_iff.mpr hx⟩
    have hk := Submodule.eq_of_le_of_finrank_eq hLK (hL.trans hK.symm)
    exact Subtype.ext (heL.symm.trans (hk ▸ heK))
  refine ⟨P,?_⟩
  rw [he,hd',heq,Finset.sum_singleton,Finset.sum_singleton,ENNReal.ofReal_natCast]

end LeanGeometry.Ilmanen1995
