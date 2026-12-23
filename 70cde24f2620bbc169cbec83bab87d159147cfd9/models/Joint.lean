module

import LeanGeometry.Compat.Grassmannian.PaperLib
import LeanGeometry.Compat.Grassmannian.Surface

open LeanGeometry.Compat LeanGeometry.Ilmanen1995 MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Converting an operator in either direction retains its action on every vector.
example (Q : SurfacePlane E) (x : E) :
    (projectionGrassmannianEquiv E 2 ((surfacePlaneEquiv E).symm Q)).val x = Q.val x := by
  rw [val_projectionGrassmannianEquiv, ← val_surfacePlaneEquiv, IsometryEquiv.apply_symm_apply]

example (Q : projectionGrassmannian E 2) (x : E) :
    (surfacePlaneEquiv E ((projectionGrassmannianEquiv E 2).symm Q)).val x = Q.val x := by
  rw [val_surfacePlaneEquiv, ← val_projectionGrassmannianEquiv, IsometryEquiv.apply_symm_apply]

-- Borel measure round trip, including measures of infinite mass.
example (μ : Measure (SurfacePlane E)) :
    let e := (surfacePlaneEquiv E).symm.trans (projectionGrassmannianEquiv E 2)
    (μ.map e).map e.symm = μ := by
  intro e
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
