module

public import LeanGeometry.Geometry.Kahler.PrimitiveMeasure
public import LeanGeometry.Geometry.Kahler.PrimitiveEstimate

/-! # Pushing a continuous density along a proper projection

Properness over compact subsets gives the local finiteness and
integrability needed for smooth tests, even without a finite total
mass upstairs.
-/

public section
namespace LeanGeometry.Kahler

open MeasureTheory TopologicalSpace Set Filter
open scoped Distributions

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X}

/-- Smooth compact tests of a density pushforward are integrable under
a proper map. The pushforward is finite on each compact subset of its
open base. -/
theorem map_density_tests [IsFiniteMeasureOnCompacts ν] {B : Opens E} {π : X → E}
    (hπ : Measurable π) (hB : ∀ x, π x ∈ B)
    (hproper : ∀ K : Set E, IsCompact K → K ⊆ B → IsCompact (π ⁻¹' K))
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 ≤ v x) :
    let μ := (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π
    (∀ᵐ y ∂μ, y ∈ B) ∧ (∀ K : Set E, K ⊆ B → IsCompact K → μ K < ⊤) ∧
      (∀ η : 𝓓(B, ℝ), Integrable η μ ∧
        (∫ y, η y ∂μ) = ∫ x, v x * η (π x) ∂ν) := by
  intro μ
  have hfin (K : Set E) (hk : K ⊆ B) (hc : IsCompact K) : μ K < ⊤ := by
    have hi : IntegrableOn v (π ⁻¹' K) ν := hv.continuousOn.integrableOn_compact (hproper K hc hk)
    unfold μ
    rw [Measure.map_apply hπ hc.measurableSet,withDensity_apply _ (hπ hc.measurableSet),
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top
  refine ⟨(ae_map_iff hπ.aemeasurable B.isOpen.measurableSet).mpr (Eventually.of_forall hB),
    hfin,fun η ↦ ?_⟩
  have hloc : LocallyIntegrableOn (fun _ ↦ (1 : ℝ)) B μ := by
    refine (locallyIntegrableOn_iff B.isOpen.isLocallyClosed).mpr fun K hk hc ↦ ?_
    exact integrableOn_const (hfin K hk hc).ne
  have hi : Integrable η μ := by simpa only [smul_eq_mul,mul_one] using η.integrable_smul hloc
  exact ⟨hi,(integral_mul_of_map_density hπ hv.aemeasurable
    (Eventually.of_forall hn) rfl hi).2.symm⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [T2Space X] in
/-- A strictly positive continuous density on a nonzero measure has
nonzero pushforward. -/
theorem map_density_ne_zero [NeZero ν] {π : X → E} (hπ : Measurable π)
    {v : X → ℝ} (hv : Continuous v) (hn : ∀ x, 0 < v x) :
    (ν.withDensity (fun x ↦ ENNReal.ofReal (v x))).map π ≠ 0 := by
  rw [Measure.map_ne_zero_iff hπ.aemeasurable]
  intro h
  obtain ⟨x,hx⟩ := ((withDensity_eq_zero_iff hv.aemeasurable.ennreal_ofReal).mp h).exists
  exact (ENNReal.ofReal_pos.mpr (hn x)).ne' hx

end LeanGeometry.Kahler
