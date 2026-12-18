module

public import OpenGACompat.GeometricMeasureTheory.Grassmannian
public import LeanGeometry.GMT.Varifold.Surface

/-! # OpenGA two-planes and the surface varifold model

The surface model stores an orthogonal projection. Its range recovers the
plane without a choice of a basis or orientation.
-/

namespace LeanGeometry.Compat

open Ilmanen1995

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Identify OpenGA two-planes with the planes used by the Ilmanen development. -/
@[expose] public noncomputable def surfacePlaneEquiv :
    OpenGA.Grassmannian E 2 ≃ᵢ SurfacePlane E where
  toFun W := SurfacePlane.ofSubmodule W.plane W.finrank_plane
  invFun P := ⟨P.val.range, by
    obtain ⟨W, hW, hP⟩ := P.property
    rw [← hP, Submodule.range_starProjection, hW]⟩
  left_inv W := Subtype.ext (Submodule.range_starProjection W.plane)
  right_inv P := by
    apply Subtype.ext
    change P.val.range.starProjection = P.val
    obtain ⟨W, _, hP⟩ := P.property
    rw [← hP]
    exact congrArg (fun K : Submodule ℝ E ↦ K.starProjection) (Submodule.range_starProjection W)
  isometry_toFun _ _ := rfl

variable {E}

@[simp] public theorem val_surfacePlaneEquiv (W : OpenGA.Grassmannian E 2) :
    (surfacePlaneEquiv E W).val = W.projection := rfl

@[simp] public theorem plane_surfacePlaneEquiv_symm (P : SurfacePlane E) :
    ((surfacePlaneEquiv E).symm P).plane = P.val.range := rfl

end LeanGeometry.Compat
