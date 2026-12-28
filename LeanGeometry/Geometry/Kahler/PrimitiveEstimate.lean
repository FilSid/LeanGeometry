module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # First mixed mass from a cutoff and two pushforwards

The intermediate metric and the endpoint have normalized vertical
densities with the same pushforward. This suffices to cancel the
limiting base Hessian using one weak trace identity. Integration
along individual fibers and a measurable choice of sections are
not needed for this step.
-/

public section
namespace LeanGeometry.Kahler

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} {π : X → Y} {l : Filter I}

/-- An integrable base function remains integrable against the vertical
density, with its integral unchanged by pullback. -/
theorem integral_mul_of_map_density {v : X → ℝ} (hπ : Measurable π)
    (hv : AEMeasurable v ν) (hn : ∀ᵐ x ∂ν, 0 ≤ v x)
    (hmap : (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π = μ)
    {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ v x * f (π x)) ν ∧ (∫ x, v x * f (π x) ∂ν) = ∫ y, f y ∂μ := by
  let w := fun x ↦ ENNReal.ofReal (v x)
  have hw : AEMeasurable w ν := hv.ennreal_ofReal
  have htop : ∀ᵐ x ∂ν, w x < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [← hmap] at hf ⊢
  have he : (fun x ↦ v x * f (π x)) =ᵐ[ν] (fun x ↦ (w x).toReal • (f ∘ π) x) := by
    filter_upwards [hn] with x hx
    rw [show (w x).toReal = v x from ENNReal.toReal_ofReal hx]
    rfl
  refine ⟨(integrable_congr he).mpr ((integrable_withDensity_iff_integrable_smul₀'
    hw htop).mp (hf.comp_measurable hπ)),?_⟩
  rw [integral_congr_ae he, ← integral_withDensity_eq_integral_toReal_smul₀ hw htop,
    integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  rfl

private theorem tendsto_error {u W : I → X → ℝ} {K' : Set Y} {ψ : Y → ℝ}
    (hπ : Measurable π) (hW : ∀ j, AEMeasurable (W j) ν)
    (hn : ∀ j, ∀ᵐ x ∂ν, 0 ≤ W j x)
    (hmap : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (W j x))).map π = μ)
    (hu : TendstoUniformlyOn u 0 l (π ⁻¹' K'))
    (hψ : Integrable ψ μ) (hs : ∀ y, y ∉ K' → ψ y = 0) :
    Tendsto (fun j ↦ ∫ x, W j x * (u j x * ψ (π x)) ∂ν) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt hε (∫ y, ‖ψ y‖ ∂μ)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with j hj
  obtain ⟨hi,he⟩ := integral_mul_of_map_density hπ (hW j) (hn j) (hmap j) hψ.norm
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul δ) ?_) ?_
  · filter_upwards [hn j] with x hx
    by_cases hk : π x ∈ K'
    · have hb : ‖u j x‖ ≤ δ := by simpa only [Pi.zero_apply,dist_zero_left] using (hj x hk).le
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hx,mul_left_comm δ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hx
    simp [hs _ hk]
  rw [integral_const_mul,he,mul_comm]
  exact hlt

/-- The normalized first mixed mass vanishes locally when both vertical
pushforwards equal the same fixed base measure. Here G is the smooth
endpoint trace density and m subtracts the weak horizontal trace. -/
theorem tendsto_lintegral_of_trace_test {K K' : Set Y} {U V W G m : I → X → ℝ}
    {χ ψ θ b : Y → ℝ} {ε : I → ℝ} {a : ℝ}
    (hπ : Measurable π) (hK : MeasurableSet K)
    (hχ : ∀ y, 0 ≤ χ y) (hχK : ∀ y ∈ K, 1 ≤ χ y)
    (hψ : Integrable ψ μ) (hs : ∀ y, y ∉ K' → ψ y = 0)
    (hb : Integrable (fun y ↦ b y * ψ y) μ) (hθ : Integrable (fun y ↦ χ y * θ y) μ)
    (hweak : (∫ y, b y * ψ y ∂μ) = ∫ y, χ y * θ y ∂μ)
    (hV : ∀ j, AEMeasurable (V j) ν) (hV₀ : ∀ j, ∀ᵐ x ∂ν, 0 ≤ V j x)
    (hVπ : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (V j x))).map π = μ)
    (hW : ∀ j, AEMeasurable (W j) ν) (hW₀ : ∀ j, ∀ᵐ x ∂ν, 0 ≤ W j x)
    (hWπ : ∀ j, (ν.withDensity (fun x ↦ ENNReal.ofReal (W j x))).map π = μ)
    (hu : TendstoUniformlyOn (fun j x ↦ U j x - b (π x)) 0 l (π ⁻¹' K'))
    (hε : Tendsto ε l (𝓝 0))
    (hG : ∀ j, Integrable (fun x ↦ χ (π x) * G j x) ν)
    (hi : ∀ j, Integrable (fun x ↦ W j x * (U j x * ψ (π x))) ν)
    (htest : ∀ j, (∫ x, χ (π x) * G j x ∂ν) =
      ε j * a + ∫ x, W j x * (U j x * ψ (π x)) ∂ν)
    (hm : ∀ j, ∀ᵐ x ∂ν, 0 ≤ m j x ∧ m j x = G j x - V j x * θ (π x)) :
    Tendsto (fun j ↦ ∫⁻ x in π ⁻¹' K, ENNReal.ofReal (m j x) ∂ν) l (𝓝 0) := by
  have he := tendsto_error hπ hW hW₀ hWπ hu hψ hs
  have ht := ENNReal.tendsto_ofReal ((hε.mul_const a).add he)
  rw [zero_mul,zero_add,ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ bot_le) ?_
  intro j
  obtain ⟨hv,hv'⟩ := integral_mul_of_map_density hπ (hV j) (hV₀ j) (hVπ j) hθ
  obtain ⟨hw,hw'⟩ := integral_mul_of_map_density hπ (hW j) (hW₀ j) (hWπ j) hb
  have heq : (fun x ↦ χ (π x) * m j x) =ᵐ[ν]
      (fun x ↦ χ (π x) * G j x - V j x * (χ (π x) * θ (π x))) := by
    filter_upwards [hm j] with x hx
    rw [hx.2,mul_sub,mul_left_comm (χ (π x))]
  have hint := (integrable_congr heq).mpr ((hG j).sub hv)
  have he' : (∫ x, χ (π x) * m j x ∂ν) =
      ε j * a + ∫ x, W j x * ((U j x - b (π x)) * ψ (π x)) ∂ν := by
    rw [integral_congr_ae heq,integral_sub (hG j) hv,htest,hv',← hweak,← hw',add_sub_assoc]
    simp only [sub_mul,mul_sub]
    rw [integral_sub (hi j) hw]
  have hn : ∀ᵐ x ∂ν, 0 ≤ χ (π x) * m j x :=
    (hm j).mono fun x hx ↦ mul_nonneg (hχ _) hx.1
  dsimp only
  rw [← he',ofReal_integral_eq_lintegral_ofReal hint hn,← lintegral_indicator (hπ hK)]
  refine lintegral_mono_ae ?_
  filter_upwards [hm j] with x hx
  by_cases hk : π x ∈ K
  · rw [indicator_of_mem (mem_preimage.mpr hk)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hx.1 (hχK _ hk))
  rw [indicator_of_notMem (mt mem_preimage.mp hk)]
  exact bot_le

end LeanGeometry.Kahler
