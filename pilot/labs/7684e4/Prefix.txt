module

public import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Transfer of unit tangent planes along set inclusions -/

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N M : Set E} {x : E}

omit [FiniteDimensional ℝ E] in
/-- At all sufficiently small scales the difference of the two test integrals
is bounded by a fixed constant times the finite omitted mass in a dilated ball. -/
public theorem eventually_norm_sub_setIntegral_le_of_subset {μ : Measure E}
    (hN : MeasurableSet N) (hNM : N ⊆ M)
    (hfin : ∃ s ∈ 𝓝 x, (μ.restrict M) s < ⊤) (φ : C_c(E, ℝ)) :
    ∃ R > (0 : ℝ), ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ ((M \ N) ∩ ball x (r * R)) < ⊤ ∧
      ‖(∫ y in M, φ (r⁻¹ • (y - x)) ∂μ) - (∫ y in N, φ (r⁻¹ • (y - x)) ∂μ)‖ ≤
        C * (μ ((M \ N) ∩ ball x (r * R))).toReal := by
  obtain ⟨s, hs, hμ⟩ := hfin
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR, hsupp⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_pos_norm_lt
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  refine ⟨R, hR, C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hd hR))] with r (hr : 0 < r) (hrd : r < d / R)
  let B := ball x (r * R)
  have hB : MeasurableSet B := measurableSet_ball
  have hBM : μ (B ∩ M) < ⊤ := by
    rw [← Measure.restrict_apply hB]
    exact (measure_mono ((ball_subset_ball ((lt_div_iff₀ hR).mp hrd).le).trans hds)).trans_lt hμ
  have hsmall : μ ((M \ N) ∩ B) < ⊤ :=
    (measure_mono (show (M \ N) ∩ B ⊆ B ∩ M from fun _ hy ↦ ⟨hy.2, hy.1.1⟩)).trans_lt hBM
  refine ⟨hsmall, ?_⟩
  let f (y : E) := φ (r⁻¹ • (y - x))
  have hzero : ∀ y, y ∉ B → f y = 0 := by
    intro y hy
    by_contra hne
    have hyR := hsupp (r⁻¹ • (y - x)) (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr] at hyR
    exact hy (mem_ball.mpr (by rw [dist_eq_norm]; exact hyR))
  have hloc (S : Set E) : (∫ y in S, f y ∂μ) = ∫ y in B ∩ S, f y ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, Measure.restrict_restrict hB]
  have hf : Continuous f := φ.continuous.comp (continuous_const.smul (continuous_id.sub
    continuous_const))
  have hint : IntegrableOn f (B ∩ M) μ := Measure.integrableOn_of_bounded hBM.ne
    hf.aestronglyMeasurable (M := C) (Eventually.of_forall fun y ↦ hC _)
  have heq : (B ∩ M) \ (B ∩ N) = (M \ N) ∩ B := by
    ext y
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  change ‖(∫ y in M, f y ∂μ) - (∫ y in N, f y ∂μ)‖ ≤ _
  rw [hloc M, hloc N, ← setIntegral_sdiff (hB.inter hN) hint
    (inter_subset_inter_right B hNM), heq]
  exact norm_setIntegral_le_of_norm_le_const hsmall (fun _ _ ↦ hC _)

end LeanGeometry.GMT
