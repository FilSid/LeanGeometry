module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Vector mean curvature of an immersed Euclidean chart

The definition retains its historical namespace for compatibility.
-/

namespace LeanGeometry.Ilmanen1995

open Set

variable {ι X E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- The full trace of the vector second fundamental form of a Euclidean
immersion, expressed as the normal projection of the inverse-Gram Hessian
trace. For a round sphere it points inward. -/
@[expose] public noncomputable def chartMeanCurvatureVector (F : X → E) (e : ι → X) (x : X) : E :=
  let v (i : ι) := fderiv ℝ F x (e i)
  let L := Submodule.span ℝ (range v)
  Lᗮ.starProjection (∑ i, ∑ j, (Matrix.gram ℝ v)⁻¹ i j • (fderiv ℝ (fderiv ℝ F) x (e i) (e j)))

end LeanGeometry.Ilmanen1995
