module

public import LeanGeometry.Ilmanen1995.IntegralFlatLimit
public import LeanGeometry.Ilmanen1995.DilatedApproximateTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering joint area from a projected disk measure -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Euclidean area on a plane through the origin, marked by that plane. -/
@[expose] public noncomputable def SurfacePlane.markedArea (Q : SurfacePlane E) :
    Measure (SurfaceVarifoldPoint E) := Q.area.map (fun x ↦ (x,Q))

/-- The closed position ball on the single mark `Q`. -/
@[expose] public def SurfacePlane.markedBall (Q : SurfacePlane E) (r : ℝ) :
    Set (SurfaceVarifoldPoint E) := {q | ‖q.1‖ ≤ r ∧ q.2 = Q}

omit [MeasurableSpace E] [BorelSpace E] in
public theorem SurfacePlane.isCompact_markedBall (Q : SurfacePlane E) (r : ℝ) :
    IsCompact (Q.markedBall r) := by
  have he : Q.markedBall r = Metric.closedBall (0:E) r ×ˢ {Q} := by
    ext q
    simp [markedBall]
  rw [he]
  exact (isCompact_closedBall _ _).prod isCompact_singleton

public theorem SurfacePlane.markedArea_markedBall (Q : SurfacePlane E) {r : ℝ} (hr : 0 ≤ r) :
    Q.markedArea (Q.markedBall r) = ENNReal.ofReal (Real.pi * r^2) := by
  rw [markedArea,Measure.map_apply (show Measurable (fun x : E ↦ (x,Q)) from
    measurable_id.prodMk measurable_const)
    (Q.isCompact_markedBall r).measurableSet,← Q.area_closedBall hr]
  congr 1
  ext
  simp [markedBall]

private theorem map_volume_markedArea (Q : SurfacePlane E) {P : Submodule ℝ E}
    (hP : P.starProjection = Q.val) (e : P ≃ₗᵢ[ℝ] ℂ) :
    volume.map (fun y : ℂ ↦ ((e.symm y).val,Q)) = Q.markedArea := by
  let j (y : ℂ) := (e.symm y).val
  have hj : Isometry j := isometry_subtype_coe.comp e.symm.isometry
  have hk : range j = {x | Q.val x = x} := by
    rw [← hP]
    have he : range j = range (Subtype.val : P → E) :=
      e.symm.surjective.range_comp _
    rw [he,Subtype.range_coe]
    ext x
    exact Submodule.starProjection_eq_self_iff.symm
  have hf : Measurable (fun x : E ↦ (x,Q)) := measurable_id.prodMk measurable_const
  have hvol : (μHE[2] : Measure ℂ) = volume := by
    rw [← Complex.finrank_real_complex]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  rw [SurfacePlane.markedArea,SurfacePlane.area,← hk,← hj.map_euclideanHausdorffMeasure,hvol,
    Measure.map_map hf hj.continuous.measurable]
  rfl

/-- Projection onto the fixed marked plane recovers the entire measure
on the marked disk whenever positions lie in their marks. -/
public theorem SurfacePlane.restrict_markedBall_eq_of_map_projection
    (Q : SurfacePlane E) {P : Submodule ℝ E} (hP : P.starProjection = Q.val)
    (e : P ≃ₗᵢ[ℝ] ℂ) {V : Measure (SurfaceVarifoldPoint E)}
    (hrad : ∀ᵐ q ∂V, q.2.val q.1 = q.1) {b : ℝ≥0∞}
    (hm : (V.restrict (Q.markedBall 1)).map
      (fun q ↦ e (P.orthogonalProjectionOnto q.1)) =
        b • volume.restrict (Metric.closedBall (0:ℂ) 1)) :
    V.restrict (Q.markedBall 1) = b • Q.markedArea.restrict (Q.markedBall 1) := by
  let p (q : SurfaceVarifoldPoint E) := e (P.orthogonalProjectionOnto q.1)
  let j (y : ℂ) := ((e.symm y).val,Q)
  have hp : Measurable p :=
    (e.continuous.comp (P.orthogonalProjectionOnto.continuous.comp continuous_fst)).measurable
  have hj : Measurable j :=
    (continuous_subtype_val.comp e.symm.continuous).measurable.prodMk measurable_const
  have hB := (Q.isCompact_markedBall 1).measurableSet
  have he : j ∘ p =ᵐ[V.restrict (Q.markedBall 1)] id := by
    filter_upwards [ae_restrict_of_ae hrad,ae_restrict_mem hB] with q hq h
    simp only [comp_apply,p,j,e.symm_apply_apply,id_eq]
    apply Prod.ext
    · change P.starProjection q.1 = q.1
      rw [hP,← h.2,hq]
    · exact h.2.symm
  have hpre : j ⁻¹' Q.markedBall 1 = Metric.closedBall (0:ℂ) 1 := by
    ext y
    simp [j,markedBall]
    change ‖e.symm y‖ ≤ 1 ↔ _
    rw [e.symm.norm_map]
  have h := congrArg (Measure.map j) hm
  rw [Measure.map_map hj hp,Measure.map_congr he,Measure.map_id,Measure.map_smul _ hj.aemeasurable,
    ← hpre,← Measure.restrict_map hj hB,map_volume_markedArea Q hP e] at h
  exact h

end LeanGeometry.Ilmanen1995
