module

public import LeanGeometry.GMT.Rectifiable.Density
public import PaperLib.MeasureTheory.Geometric.Varifold
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Unit blow-up implies PaperLib's approximate tangent condition

Use vague convergence on two continuity sets. The first is the unit ball and
the second is the part of it outside a cone. The latter has closure meeting
the limiting plane only at zero, which is null in positive dimension.
-/

namespace LeanGeometry.Compat

open Filter MeasureTheory Metric Set Topology GMT
open scoped ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    {M : Set E} {x : E} {P : OpenGA.Grassmannian E m}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem plane_infDist_smul (W : Submodule ℝ E) (z : E) {c : ℝ} (hc : 0 < c) :
    infDist (c • z) (W : Set E) = c * infDist z (W : Set E) := by
  have hW : c • (W : Set E) = (W : Set E) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact W.smul_mem c hu
    · intro hy
      exact ⟨c⁻¹ • y, W.smul_mem _ hy, smul_inv_smul₀ hc.ne' y⟩
  simpa only [hW, Real.norm_of_nonneg hc.le] using infDist_smul₀ c (W : Set E) z

/-- Unit-plane blow-up gives positive upper density and the exterior-cone
criterion in PaperLib. This implication is pointwise and uses no global
rectifiability hypothesis. -/
public theorem approximateTangentPlaneAt_of_unit (hm : 0 < m) (h : HasUnitTangentAt M x P) :
    IsApproximateTangentPlaneAt m M x P.plane := by
  refine ⟨P.finrank_plane, ?_, fun ε hε ↦ ?_⟩
  · rw [h.closedBall_density_one.limsup_eq]
    exact zero_lt_one
  let S := closedBall (0 : E) 1 ∩ {y | ε * ‖y‖ < infDist y (P.plane : Set E)}
  have hs : MeasurableSet S := measurableSet_closedBall.inter
    (isOpen_lt (continuous_const.mul continuous_norm)
      (continuous_infDist_pt _)).measurableSet
  have hclosure : closure S ⊆ {y | ε * ‖y‖ ≤ infDist y (P.plane : Set E)} :=
    closure_minimal (fun y hy ↦ le_of_lt (show ε * ‖y‖ < infDist y (P.plane : Set E) from hy.2))
      (isClosed_le (continuous_const.mul continuous_norm) (continuous_infDist_pt _))
  have hn : (μHE[m].restrict (P.plane : Set E)) (closure S) = 0 := by
    rw [restrict_plane_eq_map_volume, Measure.map_apply measurable_subtype_coe isClosed_closure.measurableSet]
    have : Nontrivial P.plane := Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ P.plane by rw [P.finrank_plane]; exact hm)
    refine measure_mono_null ?_ (measure_singleton (0 : P.plane))
    intro y hy
    have he : ε * ‖(y : E)‖ ≤ infDist (y : E) (P.plane : Set E) := hclosure hy
    rw [infDist_zero_of_mem y.property] at he
    apply Subtype.ext
    change (y : E) = 0
    by_contra hne
    exact he.not_gt (mul_pos hε (norm_pos_iff.mpr hne))
  have hl := h.tendsto_massRatio_of_null_frontier hs inter_subset_left
    (measure_mono_null frontier_subset_closure hn)
  rw [measure_mono_null subset_closure hn, ENNReal.zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have he : M ∩ (fun y ↦ r⁻¹ • (y - x)) ⁻¹' S =
      {y ∈ M ∩ closedBall x r | ε * dist y x < infDist (y - x) (P.plane : Set E)} := by
    ext y
    simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, plane_infDist_smul _ _ (inv_pos.mpr hr),
      mul_left_comm ε r⁻¹, mul_lt_mul_iff_right₀ (inv_pos.mpr hr), dist_eq_norm, and_assoc,
      inv_mul_le_iff₀ hr, mul_one, mem_closedBall, sub_zero]
  rw [he]

end LeanGeometry.Compat
