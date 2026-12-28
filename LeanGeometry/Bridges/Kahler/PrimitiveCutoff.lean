module

public import LeanGeometry.Bridges.Kahler.PrimitiveTraceTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Cutoff tests for the pushforward measure

Every compact subset of the open base admits a nonnegative smooth
majorant with support in the base. Its weak trace identity remains
valid after restriction to the base and constant rescaling.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix MeasureTheory TopologicalSpace Set
open scoped ContDiff Distributions

variable {d : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "V" => (Fin d → ℂ)
local notation "q" => euclideanModelEquiv d
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- Majorize any compact set in an open base by a nonnegative test. -/
theorem exists_testFunction_ge_one {B : Opens E} {K : Set E} (hK : IsCompact K)
    (hKB : K ⊆ B) :
    ∃ η : 𝓓(B, ℝ), (∀ y, 0 ≤ η y) ∧ (∀ y ∈ K, 1 ≤ η y) := by
  obtain ⟨O,ho,hko,hob,hc⟩ := exists_open_between_and_isCompact_closure hK B.isOpen hKB
  obtain ⟨f,hf,hf₀,hs,hf₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hko
  have hts : tsupport f = closure O := congrArg closure hs
  exact ⟨⟨f,hf,by change IsCompact (tsupport f); rwa [hts],by rwa [hts]⟩,fun y ↦ (hf₀ (mem_range_self y)).1,
    fun y hy ↦ ((hf₁ y).mp hy).ge⟩

/-- The scaled restricted base volume still satisfies the weak trace
identity, and all three integrals are finite. -/
theorem integral_trace_weakLevi_restrict (B : Opens E) (β : E → M) (b : E → ℝ)
    (hb : LocallyIntegrableOn b B volume)
    (h : ∀ v : V, let L := fun x ↦ 2 * (star v ⬝ᵥ (β x *ᵥ v)).re
      LocallyIntegrableOn L B volume ∧ ∀ η : 𝓓(B, ℝ),
        (∫ x, weakLevi η (q v) x * b x) = ∫ x, η x * L x)
    (η : 𝓓(B, ℝ)) (c : ℝ) :
    let χ := (η : E → ℝ) ∘ q
    let ψ := fun x ↦ (leviMatrix (fderiv ℝ (fderiv ℝ χ) ((euclideanModelEquiv d).symm x))).trace.re
    let μ := ENNReal.ofReal c • (volume.restrict (B : Set E))
    Integrable ψ μ ∧ (∀ x, x ∉ tsupport η → ψ x = 0) ∧
      Integrable (fun x ↦ b x * ψ x) μ ∧ Integrable (fun x ↦ η x * (β x).trace.re) μ ∧
      (∫ x, b x * ψ x ∂μ) = ∫ x, η x * (β x).trace.re ∂μ := by
  intro χ ψ μ
  obtain ⟨hψ,hs⟩ := integrable_trace_levi_test B η
  obtain ⟨hi,hj,he⟩ := integral_trace_weakLevi B β b hb h η
  have hzero (x : E) (hx : x ∉ B) : x ∉ tsupport η := fun h' ↦ hx (η.tsupport_subset h')
  have hi' : Integrable (fun x ↦ b x * ψ x) := by
    simp_rw [mul_comm (b _)]
    exact hi
  refine ⟨hψ.integrableOn.smul_measure ENNReal.ofReal_ne_top,hs,
    hi'.integrableOn.smul_measure ENNReal.ofReal_ne_top,
    hj.integrableOn.smul_measure ENNReal.ofReal_ne_top,?_⟩
  unfold μ
  rw [integral_smul_measure,integral_smul_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      exact mul_eq_zero_of_right (b x) (hs x (hzero x hx))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (hzero x hx)) _)]
  simp_rw [mul_comm (b _)]
  exact congrArg (_ • ·) he

end LeanGeometry.Kahler
