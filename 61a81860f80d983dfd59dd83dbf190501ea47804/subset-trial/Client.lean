module

import Trial
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Ilmanen1995 MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E}

example {x : E} {P : SurfacePlane E} :
    HasStrongSurfaceTangent A x P → B ⊆ A → HasStrongSurfaceTangent B x P :=
  HasStrongSurfaceTangent.mono

variable [MeasurableSpace E] [BorelSpace E]

example :
    B ⊆ A → MeasurableSet B →
    (∀ᵐ x ∂(μHE[2] : Measure E).restrict A, ∃ P, HasStrongSurfaceTangent A x P) →
    IsCountablySurfaceRectifiable B :=
  isCountablySurfaceRectifiable_subset_of_ae_strong_tangent

example (hA : MeasurableSet A)
    (ht : ∀ᵐ x ∂(μHE[2] : Measure E).restrict A, ∃ P, HasStrongSurfaceTangent A x P) :
    IsCountablySurfaceRectifiable A :=
  isCountablySurfaceRectifiable_subset_of_ae_strong_tangent (Set.Subset.refl A) hA ht

assert_no_sorry LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.mono
assert_no_sorry LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_subset_of_ae_strong_tangent

#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.mono
#print axioms LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_subset_of_ae_strong_tangent
