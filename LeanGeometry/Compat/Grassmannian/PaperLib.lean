module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import OpenGACompat.GeometricMeasureTheory.Grassmannian
public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian

/-! # Unoriented planes and PaperLib projections

OpenGA measures distances by the operator norm of the difference of projections.
Consequently PaperLib's subspace correspondence also preserves the metric.
Use `.toHomeomorph.toMeasurableEquiv` for Borel measures.
-/

namespace LeanGeometry.Compat

open MeasureTheory

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Identify an unoriented plane with its orthogonal projection of trace `m`. -/
@[expose] public noncomputable def projectionGrassmannianEquiv (m : ℕ) :
    OpenGA.Grassmannian E m ≃ᵢ projectionGrassmannian E m where
  toEquiv := submoduleEquivProjectionGrassmannian E m
  isometry_toFun _ _ := rfl

variable {E} {m : ℕ}

@[simp] public theorem val_projectionGrassmannianEquiv (W : OpenGA.Grassmannian E m) :
    (projectionGrassmannianEquiv E m W).val = W.projection := rfl

@[simp] public theorem plane_projectionGrassmannianEquiv_symm (P : projectionGrassmannian E m) :
    ((projectionGrassmannianEquiv E m).symm P).plane = P.val.range := rfl

end LeanGeometry.Compat
