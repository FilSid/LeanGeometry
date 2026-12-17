module

import LeanGeometry.GMT.Varifold.Surface
import Mathlib.Util.AssertNoSorry

/-! The mass calculation is independent of the regularity and flow theories. -/
open LeanGeometry.Ilmanen1995 MeasureTheory

example {M E : Type*} [MeasurableSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure M)
    {F : M → E} {G : M → SurfacePlane E} (hF : Measurable F) (hG : Measurable G) :
    surfaceVarifoldMass (materialSurfaceVarifold μ F G) = μ.map F :=
  surfaceVarifoldMass_materialSurfaceVarifold μ hF hG

assert_no_sorry LeanGeometry.Ilmanen1995.surfaceVarifoldMass_materialSurfaceVarifold
