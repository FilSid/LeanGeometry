module

public import LeanGeometry.Geometry.Kahler.HorizontalBochner
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Differentiating the orthogonal projection onto the span of gradients

In a local orthonormal frame, with connection coefficients zero at the
point of evaluation, the first derivatives represent the covariant
derivatives there. The proof differentiates the projection identities
and the inclusion of the gradients in the horizontal distribution.
-/

public section
namespace LeanGeometry.Kahler
open LinearMap Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- At a point where a family spans the horizontal space, derivatives
of the projection vanish by the Bochner identities for that family.
Membership is required only in a neighborhood, spanning only at the point.
The family can be redundant or empty. -/
theorem hasFDerivAt_zero_starProjection_of_bochner
    {ι : Type*} {U : E → Submodule ℝ E} {u : ι → E → E} {p : E}
    {A : ι → E →L[ℝ] E} {R : ι → ℝ}
    (hd : DifferentiableAt ℝ (fun y ↦ (U y).starProjection) p)
    (hu : ∀ i, HasFDerivAt (u i) (A i) p)
    (hmem : ∀ i, ∀ᶠ y in 𝓝 p, u i y ∈ U y)
    (hspan : U p ≤ Submodule.span ℝ (Set.range (fun i ↦ u i p)))
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric) (hR : ∀ i, 0 ≤ R i)
    (hB : ∀ i, trace ℝ E ((A i).toLinearMap * (A i).toLinearMap) + R i = 0) :
    HasFDerivAt (fun y ↦ (U y).starProjection) (0 : E →L[ℝ] E →L[ℝ] E) p := by
  let P := fun y ↦ (U y).starProjection
  let Q := fderiv ℝ P p
  let q : E →ₗ[ℝ] Module.End ℝ E := (ContinuousLinearMap.coeLM ℝ).comp Q.toLinearMap
  have hP : HasFDerivAt P Q p := hd.hasFDerivAt
  have happ (v : E) : HasFDerivAt (fun y ↦ P y v) (Q.flip v) p := by
    simpa using hP.clm_apply (hasFDerivAt_const v p)
  have hsymm (x : E) : (q x).IsSymmetric := by
    intro v w
    have hh : (fun y ↦ ⟪P y v, w⟫) = (fun y ↦ ⟪v, P y w⟫) :=
      funext fun y ↦ (U y).inner_starProjection_left_eq_right v w
    have h₁ := (happ v).inner ℝ (hasFDerivAt_const w p)
    rw [hh] at h₁
    have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L x)
      (h₁.unique ((hasFDerivAt_const v p).inner ℝ (happ w)))
    change ⟪P p v, (0 : E)⟫ + ⟪Q x v, w⟫ = ⟪v, Q x w⟫ + ⟪(0 : E), P p w⟫ at he
    rw [inner_zero_right, inner_zero_left, zero_add, add_zero] at he
    exact he
  have hproj (x v : E) : q x (P p v) + P p (q x v) = q x v := by
    have he : (fun y ↦ P y (P y v)) = (fun y ↦ P y v) :=
      funext fun y ↦ (U y).starProjection_eq_self_iff.mpr ((U y).starProjection_apply_mem v)
    have hh := hP.clm_apply (happ v)
    rw [he] at hh
    rw [add_comm]
    exact congrArg (fun L : E →L[ℝ] E ↦ L x) (hh.unique (happ v))
  have hframe (x : E) (i : ι) : q x (u i p) + P p (A i x) = A i x := by
    have he : u i =ᶠ[𝓝 p] fun y ↦ P y (u i y) :=
      (hmem i).mono fun y hy ↦ ((U y).starProjection_eq_self_iff.mpr hy).symm
    have hh := (hP.clm_apply (hu i)).congr_of_eventuallyEq he
    rw [add_comm]
    exact congrArg (fun L : E →L[ℝ] E ↦ L x) (hh.unique (hu i))
  have hr : LinearMap.range (P p).toLinearMap ≤ U p := by
    rintro _ ⟨v,rfl⟩
    exact (U p).starProjection_apply_mem v
  have hz := (parallel_projection_of_bochner (u := fun i ↦ u i p)
    (A := fun i ↦ (A i).toLinearMap) (U p).starProjection_isSymmetric
    hsymm hproj hframe (hr.trans hspan) hA hR hB).1
  have hq : Q = 0 := by
    ext x v
    exact congrArg (fun T : E →ₗ[ℝ] Module.End ℝ E ↦ T x v) hz
  rw [← hq]
  exact hP

end LeanGeometry.Kahler
