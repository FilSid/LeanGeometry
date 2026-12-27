module

public import LeanGeometry.KahlerRicciFlow.CanonicalGrowth
public import LeanGeometry.Geometry.Kahler.NumericalDimension
public import LeanGeometry.KahlerRicciFlow.NoncollapseCriterion

/-! # The numerical dimension and the volume growth exponent -/

public section
namespace KAWA
open Matrix MeasureTheory
open scoped Manifold ContDiff
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {w v a : ↥(closedForms n X)}

variable [Nonempty X]

/-- A numerical criterion for the volume bound, for each prescribed
exponent. Applying it with the Kodaira dimension requires the additional
geometric identity of the two dimensions. -/
theorem IsKahlerRicciFlowOn.volume_growth_iff_numericalDimension
    {f : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hw : IsKahler w) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      C⁻¹ * (t+1)^k ≤ topPowerIntegral hw (f t) ∧
      topPowerIntegral hw (f t) ≤ C * (t+1)^k) ↔
    k = nefNumericalDimension hw (-firstChernClass w hw) := by
  obtain ⟨a,ha⟩ := h11_exists_representative (-firstChernClass w hw)
  obtain ⟨S,hS,hz,_,he⟩ := hf.canonical_growth hw ha
  rw [nefNumericalDimension_eq hw ha S hS.ne' hz]
  exact he k

/-- The same exponent along the original ray for t ≥ 1. The comparison
constant can change when the time interval or normalization changes. -/
theorem IsKahlerRicciFlowOn.large_time_growth_iff_numericalDimension
    {f : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hw : IsKahler w) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hw (f t) ∧ topPowerIntegral hw (f t) ≤ C * t^k) ↔
    k = nefNumericalDimension hw (-firstChernClass w hw) := by
  let d := nefNumericalDimension hw (-firstChernClass w hw)
  obtain ⟨A,hA,ha⟩ := (hf.volume_growth_iff_numericalDimension hw d).mpr rfl
  have hb : 0 < A * 2^d := by positivity
  have himp (t : ℝ) (ht : 1 ≤ t) :
      A⁻¹ * t^d ≤ topPowerIntegral hw (f t) ∧
      topPowerIntegral hw (f t) ≤ A * 2^d * t^d := by
    have ht' := zero_le_one.trans ht
    obtain ⟨l,u⟩ := ha t ht'
    rw [mul_assoc, ← mul_pow]
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht' (le_add_of_nonneg_right
      one_pos.le) d) (inv_pos.mpr hA).le).trans l, u.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d) hA.le
  constructor
  · rintro ⟨B,hB,hk⟩
    apply le_antisymm
    · exact VolumeGrowth.le_of_power_bounds hB hb fun t ht ↦
        (hk (t+1) (by linarith)).1.trans (himp _ (by linarith : 1 ≤ t+1)).2
    · exact VolumeGrowth.le_of_power_bounds hA hB fun t ht ↦
        (himp (t+1) (by linarith)).1.trans (hk _ (by linarith : 1 ≤ t+1)).2
  · intro he
    change k = d at he
    rw [he]
    refine ⟨_,hb,fun t ht ↦ ⟨?_,(himp t ht).2⟩⟩
    have hle : A ≤ A * 2^d := le_mul_of_one_le_right hA.le (one_le_pow₀ (by norm_num))
    have hu : (A * 2^d)⁻¹ ≤ A⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hA hle
    exact (mul_le_mul_of_nonneg_right hu (pow_nonneg (zero_le_one.trans ht) d)).trans
      (himp t ht).1

/-- Changing the initial Kähler metric or the solution preserves the volume
growth exponent whenever both flows are defined for all nonnegative time. -/
theorem IsKahlerRicciFlowOn.same_volume_exponents
    {f g : ℝ → ↥(closedForms n X)} (hf : IsKahlerRicciFlowOn w f ⊤)
    (hg : IsKahlerRicciFlowOn v g ⊤) (hw : IsKahler w) (hv : IsKahler v) (k : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hw (f t) ∧ topPowerIntegral hw (f t) ≤ C * t^k) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      C⁻¹ * t^k ≤ topPowerIntegral hv (g t) ∧ topPowerIntegral hv (g t) ≤ C * t^k) := by
  rw [hf.large_time_growth_iff_numericalDimension hw,
    hg.large_time_growth_iff_numericalDimension hv,
    nefNumericalDimension_independent hw hv (hf.nef_of_immortal hw), firstChernClass_eq hw hv]

end KAWA
