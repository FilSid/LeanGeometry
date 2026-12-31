module

import LeanGeometry.Geometry.Complex.LinearStabilizerMeasure
import Mathlib.Util.AssertNoSorry

section
open LeanGeometry MeasureTheory Set

variable {H E : Type*} [Group H] [Finite H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : ContRepresentation ℂ H E)
local notation "σ" => (ContRepresentation.toRepresentation ℂ H E ρ)

example [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hi : Function.Injective ρ) :
    ∀ᵐ z ∂μ, (σ).stabilizer z = ⊥ :=
  ae_free_linear ρ μ hi

variable (D : Submodule ℂ E) [FiniteDimensional ℂ D] [MeasurableSpace D] [BorelSpace D]
    (μ : Measure D) [μ.IsAddHaarMeasure]

example (g : H) (hg : ¬ D ≤ (ρ g).toLinearMap.fixedSubmodule) :
    μ {z : D | ρ g z.val = z.val} = 0 ∧
    ∀ᵐ z ∂μ, (σ).stabilizer z.val = linearFixingSubgroup ρ D :=
  ⟨addHaar_fixedSubmodule_comap_eq_zero ρ D μ hg, ae_stabilizer_eq_linearFixingSubgroup ρ D μ⟩

example (hD : D ∈ (σ).reflectingHyperplanes) {F : Submodule ℂ E}
    (hF : F ∈ (σ).reflectingHyperplanes) (hne : F ≠ D) :
    μ {z : D | z.val ∈ F} = 0 :=
  addHaar_inter_reflectingHyperplanes_eq_zero ρ D μ hD hF hne

assert_no_sorry LeanGeometry.ae_free_linear
assert_no_sorry LeanGeometry.addHaar_fixedSubmodule_comap_eq_zero
assert_no_sorry LeanGeometry.ae_stabilizer_eq_linearFixingSubgroup
assert_no_sorry LeanGeometry.addHaar_inter_reflectingHyperplanes_eq_zero

end
