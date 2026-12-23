module

import LeanGeometry.Compat.Rectifiable.Surface

open LeanGeometry.Compat LeanGeometry.Ilmanen1995 TauCeti

-- Specialization in the full earlier domain.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : Set E) :
    IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

-- Original surface setting, with an inner product.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (A : Set E) :
    IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A :=
  isCountablySurfaceRectifiable_iff A

-- Depend only on the instances shared by both source definitions.
example {E : Type*} [g : NormedAddCommGroup E] [m : MeasurableSpace E] [b : BorelSpace E] :
    ∀ A : Set E, IsCountablySurfaceRectifiable A ↔ CountablyRectifiable 2 A :=
  @isCountablySurfaceRectifiable_iff E g m b
