module

public import LeanGeometry.GMT.Rectifiable.TangentPlane
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal

/-- At small scales the difference of the two normalized integrals is controlled by
the omitted mass in a dilated ball. That mass is finite before passing to reals. -/
public theorem eventually_norm_sub_rescaled_integral_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {N M : Set E} {x : E} (m : ℕ)
    (hN : MeasurableSet N) (hM : MeasurableSet M) (hNM : N ⊆ M)
    (hfin : ∃ s ∈ 𝓝 x, (μ.restrict M) s < ⊤) (φ : C_c(E, ℝ)) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0,
      μ ((M \ N) ∩ ball x (r * R)) < ⊤ ∧
      ‖(r ^ m)⁻¹ * (∫ y in M, φ (r⁻¹ • (y - x)) ∂μ) -
        (r ^ m)⁻¹ * (∫ y in N, φ (r⁻¹ • (y - x)) ∂μ)‖ ≤
        (r ^ m)⁻¹ * (C * (μ ((M \ N) ∩ ball x (r * R))).toReal) := by
  obtain ⟨s, hs, hsfin⟩ := hfin
  obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨R, hR, hsupp⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨C, hC, hb⟩ :=
    (φ.hasCompactSupport.isCompact_range φ.continuous).isBounded.exists_pos_norm_le
  refine ⟨R, hR, C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hd hR))] with r (hr : 0 < r) (hsmall : r < d / R)
  let B := ball x (r * R)
  let f (y : E) := φ (r⁻¹ • (y - x))
  have hB : MeasurableSet B := measurableSet_ball
  have hMB : μ (M ∩ B) < ⊤ := by
    rw [inter_comm, ← Measure.restrict_apply hB]
    exact (measure_mono ((ball_subset_ball ((lt_div_iff₀ hR).mp hsmall).le).trans hds)).trans_lt
      hsfin
  have hD : μ ((M \ N) ∩ B) < ⊤ :=
    (measure_mono (inter_subset_inter_left B sdiff_subset)).trans_lt hMB
  have hb' (y : E) : ‖f y‖ ≤ C := hb _ (mem_range_self _)
  have hloc (S : Set E) (hS : MeasurableSet S) :
      ∫ y in S, f y ∂μ = ∫ y in S ∩ B, f y ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS inter_subset_left ?_
    intro y hy
    by_contra hne
    have h := hsupp (subset_tsupport φ (Function.mem_support.mpr hne))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr] at h
    exact hy.2 ⟨hy.1, mem_ball.mpr (by rw [dist_eq_norm]; exact h)⟩
  have hf : Continuous f :=
    φ.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))
  have hi : IntegrableOn f (M ∩ B) μ :=
    IntegrableOn.of_bound hMB hf.aestronglyMeasurable C (Eventually.of_forall hb')
  have he : (M ∩ B) \ (N ∩ B) = (M \ N) ∩ B := by
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1.1, fun hn ↦ h.2 ⟨hn, h.1.2⟩⟩, h.1.2⟩,
      fun h ↦ ⟨⟨h.1.1, h.2⟩, fun hn ↦ h.1.2 hn.1⟩⟩
  refine ⟨hD, ?_⟩
  change ‖(r ^ m)⁻¹ * (∫ y in M, f y ∂μ) - (r ^ m)⁻¹ * (∫ y in N, f y ∂μ)‖ ≤ _
  rw [← mul_sub, hloc M hM, hloc N hN,
    ← setIntegral_sdiff (hN.inter hB) hi (inter_subset_inter_left B hNM), he,
    norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le m))]
  exact mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const hD (fun y _ ↦ hb' y))
    (inv_nonneg.mpr (pow_nonneg hr.le m))

end LeanGeometry.GMT
