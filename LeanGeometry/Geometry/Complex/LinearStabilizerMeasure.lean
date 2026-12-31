module

public import LeanGeometry.Geometry.Complex.FiniteLinearStabilizer
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Almost everywhere stabilizers on a complex linear slice

The exceptional sets on a subspace are measured intrinsically, with respect to
any additive Haar measure on the subspace. The subspace need not be invariant.
-/

public section
namespace LeanGeometry

open Set MeasureTheory

variable {H E : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

private theorem addHaar_complex_submodule [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Submodule ℂ E) (hF : F ≠ ⊤) : μ (F : Set E) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  exact μ.addHaar_submodule (F.restrictScalars ℝ)
    (mt (Submodule.restrictScalars_eq_top_iff ℝ ℂ E).mp hF)

/-- A faithful countable complex representation is free almost everywhere. -/
theorem ae_free_linear [Countable H] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hi : Function.Injective ρ) : ∀ᵐ z ∂μ, (σ).stabilizer z = ⊥ := by
  rw [ae_iff, nonfree_eq_iUnion_fixedSubmodule]
  exact measure_iUnion_null_iff.mpr fun g ↦
    addHaar_complex_submodule μ _ (fixedSubmodule_ne_top_of_injective ρ hi g.property)

variable (D : Submodule ℂ E) [FiniteDimensional ℂ D] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure]

/-- A fixed locus that does not contain the whole subspace meets it in a null set. -/
theorem addHaar_fixedSubmodule_comap_eq_zero {g : H}
    (hg : ¬ D ≤ (ρ g).toLinearMap.fixedSubmodule) :
    μ (((ρ g).toLinearMap.fixedSubmodule.comap D.subtype) : Set D) = 0 := by
  apply addHaar_complex_submodule
  exact fun ht ↦ hg fun z hz ↦ Submodule.eq_top_iff'.mp ht ⟨z, hz⟩

/-- Almost every point has exactly the pointwise stabilizer of the subspace. -/
theorem ae_stabilizer_eq_linearFixingSubgroup [Countable H] :
    ∀ᵐ z ∂μ, (σ).stabilizer z.val = linearFixingSubgroup ρ D := by
  rw [ae_iff]
  change μ {z : D | (σ).stabilizer z.val = linearFixingSubgroup ρ D}ᶜ = 0
  rw [stabilizer_eq_linearFixingSubgroup_locus, compl_compl]
  exact measure_iUnion_null_iff.mpr fun g ↦ addHaar_fixedSubmodule_comap_eq_zero ρ D μ g.property

/-- Distinct reflecting hyperplanes intersect in a null set on the first hyperplane. -/
theorem addHaar_inter_reflectingHyperplanes_eq_zero [Finite H]
    (hD : D ∈ (σ).reflectingHyperplanes) {F : Submodule ℂ E}
    (hF : F ∈ (σ).reflectingHyperplanes) (hne : F ≠ D) :
    μ {z : D | z.val ∈ F} = 0 := by
  obtain ⟨g, hg, rfl⟩ := (σ).mem_reflectingHyperplanes.mp hF
  apply addHaar_fixedSubmodule_comap_eq_zero ρ D μ (g := g)
  intro h
  apply hne
  refine (σ).fixedSubmodule_eq_of_mem_reflectingHyperplanes hD ?_ h
  intro he
  rw [LinearMap.fixedSubmodule_eq_top_iff.2 he] at hg
  simp only [Module.finrank_zero_of_subsingleton, zero_ne_one] at hg

end LeanGeometry
