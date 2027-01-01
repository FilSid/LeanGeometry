module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integration of local representatives on disjoint measurable sets -/

namespace LeanGeometry

open MeasureTheory Set Function

/-- Integrals of local representatives on disjoint measurable pieces sum absolutely
to the integral of the common function on the union. -/
public theorem hasSum_setIntegral_of_eqOn {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Countable ι]
    {μ : Measure X} {T : ι → Set X} {f : X → E} (g : ι → X → E)
    (hm : ∀ i, MeasurableSet (T i)) (hd : Pairwise (Disjoint on T))
    (hf : Integrable f μ) (he : ∀ i, EqOn (g i) f (T i)) :
    (∀ i, IntegrableOn (g i) (T i) μ) ∧
    Summable (fun i ↦ ‖∫ p in T i, g i p ∂μ‖) ∧
    HasSum (fun i ↦ ∫ p in T i, g i p ∂μ) (∫ p in ⋃ i, T i, f p ∂μ) := by
  refine ⟨fun i ↦ (integrableOn_congr_fun (he i) (hm i)).mpr hf.integrableOn, ?_⟩
  simp_rw [fun i ↦ setIntegral_congr_fun (μ := μ) (hm i) (he i)]
  refine ⟨?_, hasSum_integral_iUnion hm hd hf.integrableOn⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm f)
    (hasSum_integral_iUnion hm hd hf.norm.integrableOn).summable

end LeanGeometry
