module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # Properness from radial growth outside the unit ball -/

public section
namespace LeanGeometry

open Metric

/-- A continuous map with singleton fiber over the image of the origin is
proper if its distance from that image grows at least linearly along rays. -/
theorem isProperMap_of_radial_growth {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Y]
    {F : E → Y} (hF : Continuous F) (hzero : ∀ x, F x = F 0 → x = 0)
    (hg : ∀ r : ℝ, 1 ≤ r → ∀ x, r * ‖F x - F 0‖ ≤ ‖F (r • x) - F 0‖) :
    IsProperMap F := by
  have hpos : ∀ x ∈ sphere (0 : E) 1, 0 < ‖F x - F 0‖ := by
    intro x hx
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun he ↦ ?_)
    exact (mem_sphere_zero_iff_norm.mp hx).trans_ne one_ne_zero
      (norm_eq_zero.mpr (hzero x he))
  obtain ⟨c, hc, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (hF.sub (continuous_const (y := F 0))).norm.continuousOn hpos
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hF, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (F 0)
  refine (isCompact_closedBall (0 : E) (max 1 (R / c))).of_isClosed_subset
    (hK.isClosed.preimage hF) ?_
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  rcases le_total ‖x‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  refine le_max_of_le_right ((le_div_iff₀ hc).mpr ?_)
  have hn : ‖x‖ ≠ 0 := (zero_lt_one.trans_le h).ne'
  have hu := hmin (‖x‖⁻¹ • x)
    (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hn)))
  have hb := hg ‖x‖ h (‖x‖⁻¹ • x)
  rw [smul_inv_smul₀ hn] at hb
  refine (mul_le_mul_of_nonneg_left hu (norm_nonneg x)).trans (hb.trans ?_)
  rw [← dist_eq_norm]
  exact mem_closedBall.mp (hR hx)

end LeanGeometry
