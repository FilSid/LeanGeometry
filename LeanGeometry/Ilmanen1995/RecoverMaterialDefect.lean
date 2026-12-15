module

public import LeanGeometry.Ilmanen1995.NormalizedLowDefectSlices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Recover the defect in the original material scale -/

namespace LeanGeometry.Ilmanen1995

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Plane" => ℝ × ℝ
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [MeasurableSpace M]

omit [FiniteDimensional ℝ E] in
/-- Inverse spatial dilations recover the entire material slice. -/
public theorem ProperImmersedSurfaceSlice.parabolicZoom_inv_zero
    (S : ProperImmersedSurfaceSlice M E) {a : ℝ} (ha : 0 < a) :
    (S.parabolicZoom 0 (inv_pos.mpr ha)).parabolicZoom 0 ha = S := by
  cases S
  simp only [parabolicZoom,sub_zero,inv_inv,inv_smul_smul₀ ha.ne',smul_smul,
    ← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,
    ENNReal.ofReal_one,one_smul]

/-- Vanishing local defect in the material scales of the original
sequence, with its actual (varying) remaining time. -/
public theorem tendsto_defectLIntegral_of_unit_zooms
    (S : ℕ → ProperImmersedSurfaceSlice M E) {τ : ℕ → ℝ} (hp : ∀ i, 0 < τ i)
    (ht : Tendsto τ atTop (𝓝 1))
    (hDef : ∀ R : ℝ, 0 < R →
      Tendsto (fun i ↦ (S i).defectLIntegral 1 R) atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun i ↦ ((S i).parabolicZoom 0 (inv_pos.mpr
      (Real.sqrt_pos.mpr (hp i)))).defectLIntegral (τ i) R) atTop (𝓝 0) := by
  have h : Tendsto (fun i ↦ Real.sqrt (τ i)) atTop (𝓝 1) := by
    simpa using ht.sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hDef (2*R) (by positivity)) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with i hi
  let U := (S i).parabolicZoom 0 (inv_pos.mpr (Real.sqrt_pos.mpr (hp i)))
  have he := U.defectLIntegral_normalizeRemainingTime (hp i) (2*R)
  unfold U at he
  rw [ProperImmersedSurfaceSlice.parabolicZoom_inv_zero] at he
  rw [he]
  unfold ProperImmersedSurfaceSlice.defectLIntegral ProperImmersedSurfaceSlice.preimageBall
  have hb : R ≤ Real.sqrt (τ i) * (2*R) := by nlinarith
  exact lintegral_mono' (Measure.restrict_mono
    (preimage_mono (Metric.ball_subset_ball hb)) le_rfl) le_rfl

end LeanGeometry.Ilmanen1995
