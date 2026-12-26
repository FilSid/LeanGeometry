module

public import Transfer

namespace LeanGeometry.GMT

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-- Enlarging a measurable set by a set of vanishing mass ratio preserves its unit
tangent plane when the larger set has locally finite measure at the point. -/
public theorem HasUnitTangentAt.of_subset_of_tendsto_sdiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {N M : Set E} {x : E} {P : OpenGA.Grassmannian E m}
    (hN : MeasurableSet N) (hM : MeasurableSet M) (hNM : N ⊆ M)
    (hfin : ∃ s ∈ 𝓝 x, ((μHE[m] : Measure E).restrict M) s < ⊤)
    (ht : HasUnitTangentAt N x P)
    (hd : Tendsto (fun r : ℝ ↦ (μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x r) /
      (ENNReal.ofReal r) ^ m) (𝓝[>] 0) (𝓝 0)) :
    HasUnitTangentAt M x P := by
  refine ⟨ht.1, hfin, fun φ ↦ ?_⟩
  obtain ⟨R, hR, C, _, hest⟩ :=
    eventually_norm_sub_rescaled_integral_le m hN hM hNM hfin φ
  have hscale : Tendsto (fun r : ℝ ↦ r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [id_eq, zero_mul] using
        (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).mul_const R
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hr hR
  -- At radius r * R the density denominator contributes an extra factor R ^ m.
  have hbound : Tendsto (fun r : ℝ ↦ (r ^ m)⁻¹ *
      (C * ((μHE[m] : Measure E) ((M \ N) ∩ Metric.ball x (r * R))).toReal))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hd.comp hscale)).mul_const
      (R ^ m) |>.const_mul C
    rw [ENNReal.toReal_zero, zero_mul, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_pos hr hR).le,
      mul_pow, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero m hR.ne'),
      ← mul_div_assoc, div_eq_inv_mul]
  have hdiff := squeeze_zero_norm' (hest.mono fun _ h ↦ h.2) hbound
  simpa only [sub_add_cancel, zero_add] using hdiff.add (ht.2.2 φ)

end LeanGeometry.GMT
