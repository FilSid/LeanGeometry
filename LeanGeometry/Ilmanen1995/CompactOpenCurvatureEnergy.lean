module

public import LeanGeometry.Ilmanen1995.ClopenSliceRestriction
import all LeanGeometry.Ilmanen1995.ClopenSliceRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An energy threshold for whole components of a proper immersion -/

namespace LeanGeometry.Ilmanen1995

open Filter Function Set MeasureTheory Topology
open scoped ContDiff ENNReal Manifold
open TopologicalSpace (Opens)

namespace ProperImmersedSurfaceSlice

local notation "Plane" => ℝ × ℝ
local notation "planeModel" => 𝓘(ℝ, Plane)
local notation "frame" => (![(1, 0), (0, 1)] : Fin 2 → Plane)

variable {M E : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [ChartedSpace Plane M] [T2Space M] [SecondCountableTopology M]
  [IsManifold planeModel ∞ M] (S : ProperImmersedSurfaceSlice M E)

private theorem pi_le_two_total_energy [CompactSpace M] [Nonempty M] :
    Real.pi ≤ 2 * ∫ x, S.secondFundamentalSq x ∂S.area := by
  let := S.area_compact_finite
  let x := Classical.arbitrary M
  have hi : Integrable S.secondFundamentalSq S.area :=
    S.continuous_secondFundamentalSq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : Tendsto (fun R : ℝ ↦ 32 * S.area.real univ / R^2 +
      2 * ∫ x, S.secondFundamentalSq x ∂S.area) atTop
      (𝓝 (2 * ∫ x, S.secondFundamentalSq x ∂S.area)) := by
    simpa using ((tendsto_const_nhds (x := 32 * S.area.real univ)).div_atTop
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0) : Tendsto (fun R : ℝ ↦ R^2) atTop atTop)).add
      (tendsto_const_nhds (x := 2 * ∫ x, S.secondFundamentalSq x ∂S.area))
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  apply (S.pi_le_mass_and_energy_of_mem_range (mem_range_self x) hR).trans
  apply add_le_add
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)) (by norm_num)) (sq_nonneg _)
  have hj : Integrable (fun x ↦ ‖S.meanCurvature x‖^2) S.area :=
    (S.continuous_meanCurvature.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply (setIntegral_le_integral hj (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
  rw [← integral_const_mul]
  apply integral_mono hj (hi.const_mul 2)
  intro x
  obtain ⟨i,hix⟩ := S.cover x
  dsimp only
  rw [S.secondFundamentalSq_eq_chart hix]
  exact S.norm_meanCurvature_sq_le_two_chartSecondFundamentalSq hix

/-- A nonempty compact open part of the material surface has a universal
energy cost. Its image may overlap the image of any other part. -/
public theorem pi_le_two_integral_secondFundamentalSq_of_compact_open
    {Z : Set M} (hZ : IsCompact Z) (hO : IsOpen Z) (h : Z.Nonempty) :
    Real.pi ≤ 2 * ∫ x in Z, S.secondFundamentalSq x ∂S.area := by
  let U : Opens M := ⟨Z,hO⟩
  have hn : Nonempty U := h.to_subtype
  let : CompactSpace U := isCompact_iff_compactSpace.mp hZ
  obtain ⟨T,_,hT,hA⟩ := exists_clopen_restriction U S hZ.isClosed hn
  have hπ := T.pi_le_two_total_energy
  simp_rw [hA,hT] at hπ
  exact hπ.trans_eq (congrArg (2 * ·) (integral_subtype_comap hO.measurableSet S.secondFundamentalSq))

private theorem no_compact_open_of_small_energy {K : Set M} (hK : IsCompact K)
    (he : (∫ x in K, S.secondFundamentalSq x ∂S.area) < Real.pi/2)
    (Z : Set M) (hn : Z.Nonempty) (hc : IsCompact Z) (ho : IsOpen Z) (hs : Z ⊆ K) : False := by
  let := S.area_compact_finite
  have hle := setIntegral_mono_set (μ := S.area) (s := Z)
    (S.continuous_secondFundamentalSq.continuousOn.integrableOn_compact hK)
    (Eventually.of_forall S.secondFundamentalSq_nonneg) (Eventually.of_forall fun _ ↦ @hs _)
  linarith only [hle,he,S.pi_le_two_integral_secondFundamentalSq_of_compact_open hc ho hn]

end ProperImmersedSurfaceSlice

end LeanGeometry.Ilmanen1995
