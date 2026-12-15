module

public import LeanGeometry.Ilmanen1995.FlatStationaryTangent
import Mathlib.Tactic.Linarith

/-! # Regions for projection counting near a flat limit -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The part of the position–plane space in which the cutoff might
change over the projected disk of radius three. It is compact and
misses the plane with its own mark. -/
@[expose] public def projectionTransition (P : Submodule ℝ E) (ρ δ : ℝ) :
    Set (SurfaceVarifoldPoint E) :=
  {q | ‖q.1‖ ≤ 5 ∧ ‖q.2.val - P.starProjection‖ ≤ ρ ∧ ‖P.orthogonalProjectionOnto q.1‖ ≤ 3 ∧
    (4 ≤ ‖q.1‖ ∨ δ ≤ ‖q.2.val - P.starProjection‖)}

/-- The open core used to bound the projected area from below. -/
@[expose] public def projectionUnitCore (P : Submodule ℝ E) (ε : ℝ) :
    Set (SurfaceVarifoldPoint E) :=
  {q | ‖q.1‖ < 1 ∧ ‖q.2.val - P.starProjection‖ < ε}

/-- A closed cylinder used for the upper bound on projected area. -/
@[expose] public def projectionUnitCylinder (P : Submodule ℝ E) (ρ : ℝ) :
    Set (SurfaceVarifoldPoint E) :=
  {q | ‖q.1‖ ≤ 5 ∧ ‖q.2.val - P.starProjection‖ ≤ ρ ∧ ‖P.orthogonalProjectionOnto q.1‖ ≤ 1}

private theorem compact_lift_of_closed {A : Set (SurfaceVarifoldPoint E)} (hA : IsClosed A)
    (h : ∀ q ∈ A, ‖q.1‖ ≤ 5) : IsCompact A := by
  refine ((isCompact_closedBall (0:E) 5).prod isCompact_univ).of_isClosed_subset hA ?_
  intro q hq
  exact ⟨by simpa using h q hq,mem_univ _⟩

public theorem isCompact_projectionTransition (P : Submodule ℝ E) (ρ δ : ℝ) :
    IsCompact (projectionTransition P ρ δ) := by
  refine compact_lift_of_closed ?_ (fun _ h ↦ h.1)
  exact (isClosed_le continuous_fst.norm continuous_const).inter <|
    (isClosed_le ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
    continuous_const).inter
    ((isClosed_le (P.orthogonalProjectionOnto.continuous.comp continuous_fst).norm continuous_const).inter
      ((isClosed_le continuous_const continuous_fst.norm).union
        (isClosed_le continuous_const
          ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm)))

public theorem isOpen_projectionUnitCore (P : Submodule ℝ E) (ε : ℝ) :
    IsOpen (projectionUnitCore P ε) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const)

public theorem isCompact_projectionUnitCylinder (P : Submodule ℝ E) (ρ : ℝ) :
    IsCompact (projectionUnitCylinder P ρ) := by
  refine compact_lift_of_closed ?_ (fun _ h ↦ h.1)
  exact (isClosed_le continuous_fst.norm continuous_const).inter <|
    (isClosed_le ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm
    continuous_const).inter
    (isClosed_le (P.orthogonalProjectionOnto.continuous.comp continuous_fst).norm continuous_const)

variable [MeasurableSpace E] [BorelSpace E]

/-- Closed disks give the same calibration as open disks. -/
public theorem SurfacePlane.area_closedBall (Q : SurfacePlane E) {r : ℝ} (hr : 0 ≤ r) :
    Q.area (Metric.closedBall 0 r) = ENNReal.ofReal (Real.pi * r^2) := by
  refine le_antisymm ?_ ((Q.area_ball hr).symm.le.trans (measure_mono Metric.ball_subset_closedBall))
  have h : Tendsto (fun s ↦ ENNReal.ofReal (Real.pi * s^2)) (𝓝[>] r)
      (𝓝 (ENNReal.ofReal (Real.pi * r^2))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id'.pow 2))).continuousWithinAt
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hlt : r < s := hs
  rw [← Q.area_ball (hr.trans hlt.le)]
  exact measure_mono (Metric.closedBall_subset_ball hlt)

/-- The two comparison sets cut out the unit disk with its full
weight, while the transition region has zero mass on the marked plane. -/
public theorem SurfacePlane.projection_calibration (Q : SurfacePlane E)
    {P : Submodule ℝ E} (hP : P.starProjection = Q.val) {ρ ε δ : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hδ : 0 < δ) (b : ℝ) :
    let W := (ENNReal.ofReal b • Q.area).map (fun z ↦ (z,Q))
    W (projectionUnitCore P ε) = ENNReal.ofReal (Real.pi*b) ∧
    W (projectionUnitCylinder P ρ) = ENNReal.ofReal (Real.pi*b) ∧
    W (projectionTransition P ρ δ) = 0 := by
  let L := {x | Q.val x = x}
  let f (x : E) := (x,Q)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have hp (x : E) (hx : x ∈ L) : ‖P.orthogonalProjectionOnto x‖ = ‖x‖ := by
    change ‖P.starProjection x‖ = _
    rw [hP,show Q.val x = x from hx]
  have hL : MeasurableSet L := (isClosed_eq Q.val.continuous continuous_id).measurableSet
  have hball : f ⁻¹' projectionUnitCore P ε ∩ L = Metric.ball 0 1 ∩ L := by
    ext x
    simp [projectionUnitCore,f,hP,hε]
  have hc : f ⁻¹' projectionUnitCylinder P ρ ∩ L = Metric.closedBall 0 1 ∩ L := by
    ext x
    change (‖x‖ ≤ 5 ∧ ‖Q.val - P.starProjection‖ ≤ ρ ∧ ‖P.orthogonalProjectionOnto x‖ ≤ 1) ∧ x ∈ L ↔ _
    rw [mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
    constructor
    · rintro ⟨⟨_,_,h⟩,hx⟩
      exact ⟨(hp x hx) ▸ h,hx⟩
    · rintro ⟨h,hx⟩
      exact ⟨⟨by linarith,by simpa [hP] using hρ.le,(hp x hx).trans_le h⟩,hx⟩
  have ht : f ⁻¹' projectionTransition P ρ δ ∩ L = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨⟨_,_,h1,h2⟩,hx⟩
    change ‖P.orthogonalProjectionOnto x‖ ≤ 3 at h1
    rw [hp x hx] at h1
    have h4 : 4 ≤ ‖x‖ := h2.resolve_right (by simp [f,hP,hδ])
    linarith
  have hmass (B : Set E) (h : Q.area B = ENNReal.ofReal (Real.pi * (1:ℝ)^2)) :
      (ENNReal.ofReal b • Q.area) B = ENNReal.ofReal (Real.pi*b) := by
    rw [smul_apply,smul_eq_mul,h,mul_comm _ (ENNReal.ofReal _),
      one_pow,mul_one,ENNReal.ofReal_mul Real.pi_pos.le]
  intro W
  refine ⟨?_,?_,?_⟩
  · rw [Measure.map_apply hf (isOpen_projectionUnitCore P ε).measurableSet]
    apply hmass
    refine Eq.trans ?_ (Q.area_ball zero_le_one)
    rw [SurfacePlane.area,Measure.restrict_apply' hL,Measure.restrict_apply' hL,hball]
  · rw [Measure.map_apply hf (isCompact_projectionUnitCylinder P ρ).measurableSet]
    apply hmass
    refine Eq.trans ?_ (Q.area_closedBall zero_le_one)
    rw [SurfacePlane.area,Measure.restrict_apply' hL,Measure.restrict_apply' hL,hc]
  · rw [Measure.map_apply hf (isCompact_projectionTransition P ρ δ).measurableSet,
      smul_apply,smul_eq_mul,SurfacePlane.area,Measure.restrict_apply' hL,ht,
      measure_empty,mul_zero]

end LeanGeometry.Ilmanen1995
