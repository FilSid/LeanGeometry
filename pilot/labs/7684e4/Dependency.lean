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

namespace LeanGeometry.GMT

open Filter MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal

/-- A unit tangent passes to a Borel superset if the omitted mass is little-o of
the dimension power of the radius and the larger set has finite mass near the centre. -/
public theorem hasUnitTangentAt_of_subset_of_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m}
    (hN : MeasurableSet N) (_hM : MeasurableSet M) (hNM : N ⊆ M)
    (hfin : ∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤)
    (ht : HasUnitTangentAt N x P)
    (hgap : Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0)) :
    HasUnitTangentAt M x P := by
  refine ⟨zero_lt_one, hfin, fun φ ↦ ?_⟩
  obtain ⟨R, hR, C, hest⟩ :=
    eventually_norm_sub_setIntegral_le_of_subset hN hNM hfin φ
  have hdil : Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_mul] using
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const R :
          Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝 (0 * R)))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hr hR
  have hbound := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (hgap.comp hdil)).const_mul (R ^ m)).const_mul C
  rw [ENNReal.toReal_zero, mul_zero, mul_zero] at hbound
  let I (S : Set E) (r : ℝ) :=
    (r ^ m)⁻¹ * ∫ y in S, φ (r⁻¹ • (y - x)) ∂μHE[m]
  have hdiff : Tendsto (fun r ↦ I M r - I N r) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [self_mem_nhdsWithin, hest] with r (hr : 0 < r) h
    dsimp only [I, Function.comp_apply]
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos hr m).le),
      ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_pos hr hR).le,
      mul_pow, div_mul_eq_div_div, mul_div_cancel₀ _ (pow_ne_zero m hR.ne'),
      div_eq_inv_mul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr (pow_pos hr m).le)
  have hsum := hdiff.add (ht.2.2 φ)
  rw [zero_add] at hsum
  exact hsum.congr' (Eventually.of_forall fun r ↦ sub_add_cancel (I M r) (I N r))

end LeanGeometry.GMT

#print LeanGeometry.GMT.hasUnitTangentAt_of_subset_of_tendsto_zero
