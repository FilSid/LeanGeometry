module

import LeanGeometry.Bridges.Grassmannian.PaperLib
import LeanGeometry.Bridges.Grassmannian.Surface
import Mathlib.Util.AssertNoSorry

/-! Both changes of coordinates are Borel in both directions and preserve the projector. -/

open LeanGeometry.Compat LeanGeometry.Ilmanen1995 MeasureTheory

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable example (m : ℕ) : OpenGA.Grassmannian E m ≃ᵐ projectionGrassmannian E m :=
  (projectionGrassmannianEquiv E m).toHomeomorph.toMeasurableEquiv

noncomputable example : OpenGA.Grassmannian E 2 ≃ᵐ SurfacePlane E :=
  (surfacePlaneEquiv E).toHomeomorph.toMeasurableEquiv

example (P : SurfacePlane E) :
    (projectionGrassmannianEquiv E 2 ((surfacePlaneEquiv E).symm P)).val = P.val := by
  rw [val_projectionGrassmannianEquiv]
  exact congrArg Subtype.val ((surfacePlaneEquiv E).apply_symm_apply P)

example (P : projectionGrassmannian E 2) :
    (surfacePlaneEquiv E ((projectionGrassmannianEquiv E 2).symm P)).val = P.val := by
  rw [val_surfacePlaneEquiv]
  exact congrArg Subtype.val ((projectionGrassmannianEquiv E 2).apply_symm_apply P)

assert_no_sorry LeanGeometry.Compat.val_projectionGrassmannianEquiv
assert_no_sorry LeanGeometry.Compat.plane_projectionGrassmannianEquiv_symm
assert_no_sorry LeanGeometry.Compat.val_surfacePlaneEquiv
assert_no_sorry LeanGeometry.Compat.plane_surfacePlaneEquiv_symm
assert_no_sorry LeanGeometry.Compat.projectionGrassmannianEquiv
assert_no_sorry LeanGeometry.Compat.surfacePlaneEquiv
#print axioms LeanGeometry.Compat.projectionGrassmannianEquiv
#print axioms LeanGeometry.Compat.surfacePlaneEquiv
