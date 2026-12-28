module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Uniqueness of a measure tested inside an open set

A measure concentrated in an open Euclidean set is determined by
smooth tests there. It suffices to check integrability on those tests.
The comparison measure is finite. No global finiteness is needed for
the measure to be identified.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
private theorem le_of_integral_test {B : Opens E} {μ ν : Measure E}
    (hi : ∀ η : 𝓓(B, ℝ), Integrable η μ)
    (he : ∀ η : 𝓓(B, ℝ), (∫ x, η x ∂μ) = ∫ x, η x ∂ν)
    {U : Set E} (hU : IsOpen U) (hUB : U ⊆ B) : μ U ≤ ν U := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := fun n ↦ Subtype.val '' compactCovering U n
  have hk (n : ℕ) : IsCompact (K n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hku (n : ℕ) : K n ⊆ U := fun _ hx ↦ by obtain ⟨x,_,rfl⟩ := hx; exact x.property
  have hm : Monotone K := fun _ _ h ↦ image_mono (compactCovering_subset U h)
  have hu : ⋃ n, K n = U := by
    simp only [K,← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_coe]
  rw [← hu,hm.measure_iUnion,hu]
  refine iSup_le fun n ↦ ?_
  obtain ⟨O,ho,hko,hou,hc⟩ := exists_open_between_and_isCompact_closure (hk n) hU (hku n)
  obtain ⟨f,hf,hf₀,hs,hf₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho (hk n).isClosed hko
  have hts : tsupport f = closure O := congrArg closure hs
  let η : 𝓓(B, ℝ) := ⟨f,hf,by change IsCompact (tsupport f); rwa [hts],
    by rw [hts]; exact hou.trans hUB⟩
  have h₀ (x : E) : η x ∈ Icc 0 1 := hf₀ (mem_range_self x)
  refine ((hi η).measure_le_integral (Eventually.of_forall fun x ↦ (h₀ x).1)
    (fun x hx ↦ ((hf₁ x).mp hx).ge)).trans ?_
  rw [he]
  refine integral_le_measure (fun x _ ↦ (h₀ x).2) ?_
  intro x hx
  exact (show η x = 0 from image_eq_zero_of_notMem_tsupport fun hh ↦
    hx (hou (hts ▸ (show x ∈ tsupport f from hh)))).le

/-- Equality against smooth compact tests determines measures
concentrated in the open set, when the second measure is finite. -/
theorem measure_eq_of_integral_test {B : Opens E} {μ ν : Measure E} [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ B) (hν : ∀ᵐ x ∂ν, x ∈ B)
    (hi : ∀ η : 𝓓(B, ℝ), Integrable η μ)
    (he : ∀ η : 𝓓(B, ℝ), (∫ x, η x ∂μ) = ∫ x, η x ∂ν) : μ = ν := by
  have hj (η : 𝓓(B, ℝ)) : Integrable η ν :=
    η.contDiff.continuous.integrable_of_hasCompactSupport η.hasCompactSupport
  have h (U : Set E) (hU : IsOpen U) : ν U = μ U := by
    rw [← Measure.measure_inter_eq_of_ae (s := U) hμ,← Measure.measure_inter_eq_of_ae (s := U) hν]
    exact le_antisymm
      (le_of_integral_test hj (fun η ↦ (he η).symm) (B.isOpen.inter hU) inter_subset_left)
      (le_of_integral_test hi he (B.isOpen.inter hU) inter_subset_left)
  exact (ext_of_generate_finite _ (BorelSpace.measurable_eq (α := E))
    isPiSystem_isOpen h (h univ isOpen_univ)).symm

end LeanGeometry.Kahler
