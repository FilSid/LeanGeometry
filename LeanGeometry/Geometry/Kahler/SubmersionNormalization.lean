module

public import LeanGeometry.Geometry.Kahler.HermitianFlatCoordinates
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-! # Pointwise normalization of a complex submersion

At a single regular point the metric on the orthogonal complement of the kernel
induces a Hermitian metric on the target. Normalizing this induced metric gives
complex linear coordinates preserving all pairings with a horizontal vector.
No metric on the base or regularity of the horizontal distribution is required.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped ContDiff InnerProductSpace

private theorem exists_rightInverse_of_isCompl {R E F : Type*} [Ring R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (L : E →ₗ[R] F) (hs : Function.Surjective L) {S : Submodule R E} (hS : IsCompl L.ker S) :
    ∃ J : F →ₗ[R] E, (∀ y, L (J y) = y) ∧ ∀ v ∈ S, J (L v) = v := by
  let q := L.ker.quotientEquivOfIsCompl S hS
  let r := L.quotKerEquivOfSurjective hs
  refine ⟨S.subtype.comp (r.symm.trans q).toLinearMap, fun y ↦ ?_, fun v hv ↦ ?_⟩
  · exact (congrArg r (q.symm_apply_apply (r.symm y))).trans (r.apply_symm_apply y)
  · change (q (r.symm (r (Submodule.Quotient.mk v)))).val = v
    rw [r.symm_apply_apply]
    exact congrArg Subtype.val (q.apply_symm_apply ⟨v, hv⟩)

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)
local notation "T" => euclideanModelEquiv d

/-- For a surjective linear map, one complex change of target coordinates
preserves the pairing of each horizontal vector with every ambient vector. -/
theorem IsPositiveForm.exists_normalized_linear_submersion (hw : IsPositiveForm w)
    (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (D : V(n) →L[ℂ] V(d)) (hD : Function.Surjective D) :
    ∃ A : V(d) ≃L[ℂ] V(d), ∀ v, (∀ u, D u = 0 → w.val e z ![u, I • v] = 0) →
      ∀ u, w.val e z ![u, I • v] = ⟪T (A (D u)), T (A (D v))⟫_ℝ := by
  obtain ⟨B₀, h₀, _⟩ := hw.exists_euclidean_coordinates e hz (ContinuousLinearMap.id ℂ V(n))
    (fun _ _ h ↦ h)
  let B := B₀.trans (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm
  have hB (u v) : w.val e z ![u, I • v] = (⟪B u, B v⟫_ℂ).re := by
    refine (h₀ u v).trans ?_
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let L := D.toLinearMap.comp B.symm.toLinearMap
  have hs : Function.Surjective L := hD.comp B.symm.surjective
  obtain ⟨R, hR, hfix⟩ := exists_rightInverse_of_isCompl L hs L.ker.isCompl_orthogonal
  let J := (B.symm.toLinearMap.comp R).toContinuousLinearMap
  have hJ : Function.LeftInverse D J := hR
  obtain ⟨A, hA, _⟩ := hw.exists_euclidean_coordinates e hz J hJ.injective
  refine ⟨A, fun v hv u ↦ ?_⟩
  have hm : B v ∈ L.kerᗮ := by
    refine Submodule.mem_orthogonal_iff_re_inner_eq_zero.mpr fun x hx ↦ ?_
    have h := hv (B.symm x) hx
    rw [hB, B.apply_symm_apply] at h
    exact h
  have hjv : J (D v) = v := by
    have h := hfix (B v) hm
    change R (D (B.symm (B v))) = B v at h
    rw [B.symm_apply_apply] at h
    exact (congrArg B.symm h).trans (B.symm_apply_apply v)
  have h := hv (u - J (D u)) (by rw [map_sub, hJ (D u), sub_self])
  rw [hB, map_sub, inner_sub_left, sub_re, sub_eq_zero] at h
  rw [← hA, hjv, hB, hB, h]

/-- Normalize the target coordinates at a point of a holomorphic submersion.
The resulting differential is an isometry on the orthogonal complement
of its kernel, also when the target has dimension zero. -/
theorem IsPositiveForm.exists_normalized_submersion (hw : IsPositiveForm w)
    (Z : X → V(d)) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (hh : ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z)) :
    ∃ A : V(d) ≃L[ℂ] V(d), ∀ v,
      (∀ u, fderiv ℂ ((A ∘ Z) ∘ e.val.symm) z u = 0 → w.val e z ![u, I • v] = 0) →
      w.val e z ![v, I • v] = ∑ j, ‖fderiv ℂ ((A ∘ Z) ∘ e.val.symm) z v j‖ ^ 2 := by
  obtain ⟨A, hA⟩ := hw.exists_normalized_linear_submersion e hz _ hsub
  have hd := (A.hasFDerivAt.comp z (hh.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨A, fun v hv ↦ ?_⟩
  rw [Function.comp_assoc, hd] at hv ⊢
  rw [hA v (fun u hu ↦ hv u (by rw [ContinuousLinearMap.comp_apply, hu, map_zero])) v,
    real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  rfl

end LeanGeometry.Kahler
