module

import Trial
import Mathlib.Util.AssertNoSorry

/-! Check the concrete coordinate change and the hypotheses visible to a caller. -/

open LeanGeometry.Compat LeanGeometry.GMT.Varifold LeanGeometry.Ilmanen1995 MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

example (X : E → E) (q : SurfaceVarifoldPoint E) :
    tangentialDivergence X (q.1, (surfacePlaneEquiv E).symm q.2) =
      surfaceVarifoldDivergence X q :=
  tangentialDivergence_surfacePlaneEquiv_symm X q

variable [MeasurableSpace E] (V : Measure (SurfaceVarifoldPoint E))

example : weight (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) =
    surfaceVarifoldMass V :=
  weight_map_surfacePlaneEquiv_symm V

example (X : E → E) :
    firstVariation (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) X =
      surfaceVarifoldFirstVariation V X :=
  firstVariation_map_surfacePlaneEquiv_symm V X

example [BorelSpace E] :
    IsStationaryOn univ (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) ↔
      IsFiniteMeasureOnCompacts V ∧ IsStationarySurfaceVarifold V :=
  isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff V

example [BorelSpace E] [hV : IsFiniteMeasureOnCompacts V] :
    IsStationaryOn univ (V.map fun q ↦ (q.1, (surfacePlaneEquiv E).symm q.2)) ↔
      IsStationarySurfaceVarifold V := by
  rw [isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff, and_iff_right hV]

assert_no_sorry LeanGeometry.Compat.tangentialDivergence_surfacePlaneEquiv_symm
assert_no_sorry LeanGeometry.Compat.weight_map_surfacePlaneEquiv_symm
assert_no_sorry LeanGeometry.Compat.firstVariation_map_surfacePlaneEquiv_symm
assert_no_sorry LeanGeometry.Compat.isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff

#print axioms LeanGeometry.Compat.tangentialDivergence_surfacePlaneEquiv_symm
#print axioms LeanGeometry.Compat.weight_map_surfacePlaneEquiv_symm
#print axioms LeanGeometry.Compat.firstVariation_map_surfacePlaneEquiv_symm
#print axioms LeanGeometry.Compat.isStationaryOn_univ_map_surfacePlaneEquiv_symm_iff
