module

public import LeanGeometry.Geometry.Complex.RealModel

/-!
# Smooth real functions in the two models

The hypotheses use the original complex charts. The continuous linear map
and its inverse preserve coordinates, so precomposition in either direction
preserves smoothness. This comparison makes no isometry claim.
-/

public section
namespace KAWA
open scoped ContDiff Manifold

noncomputable section
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]

/-- Smooth real functions are the same for both choices of real model. -/
@[expose] def smoothRealModelEquiv :
    C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯ ≃ C^∞⟮realEuclideanModel n, X; ℝ⟯ where
  toFun f := ⟨f, (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (euclideanModelEquiv n)).2 f.contMDiff⟩
  invFun f := ⟨f, (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
    (euclideanModelEquiv n)).1 f.contMDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem smoothRealModelEquiv_apply (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (x : X) :
    smoothRealModelEquiv f x = f x := rfl

theorem smoothRealModelEquiv_symm_apply (f : C^∞⟮realEuclideanModel n, X; ℝ⟯) (x : X) :
    (smoothRealModelEquiv (n := n) (X := X)).symm f x = f x := rfl

end
end KAWA
