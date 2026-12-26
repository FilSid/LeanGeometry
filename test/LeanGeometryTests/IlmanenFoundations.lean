module

import LeanGeometry.Ilmanen1995.BrakkeTestSlope
import LeanGeometry.Ilmanen1995.SurfaceVarifold
import LeanGeometry.Ilmanen1995.StrongTangentProjectionPatches
import LeanGeometry.Ilmanen1995.StaticShrinkerSpatialTangents
import Mathlib.Util.AssertNoSorry

/-! Exercise the original public names through the paper imports. -/
open LeanGeometry.Ilmanen1995 MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

example (ψ : ℝ) (G H : E) : -(ψ ^ 2) * ‖H‖ ^ 2 + ⟪(2 * ψ) • G, H⟫_ℝ ≤ ‖G‖ ^ 2 :=
  squaredCutoff_firstVariation_le ψ G H

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

example {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {F : M → E} {G : M → SurfacePlane E} (hF : Measurable F) (hG : Measurable G) :
    surfaceVarifoldMass (materialSurfaceVarifold μ F G) = μ.map F :=
  surfaceVarifoldMass_materialSurfaceVarifold μ hF hG

example [SecondCountableTopology E] {A : Set E} (hm : MeasurableSet A)
    (ht : ∀ x ∈ A, ∃ P, HasStrongSurfaceTangent A x P) :
    IsCountablySurfaceRectifiable A :=
  isCountablySurfaceRectifiable_of_strong_tangent hm ht

assert_no_sorry LeanGeometry.Ilmanen1995.IsIntegralSurfaceVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_add
assert_no_sorry LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent
assert_no_sorry LeanGeometry.Ilmanen1995.squaredCutoff_firstVariation_le
assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldMass_materialSurfaceVarifold
