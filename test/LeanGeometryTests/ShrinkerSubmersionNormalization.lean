module

import LeanGeometry.Geometry.Kahler.SubmersionNormalization
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex
open scoped ContDiff InnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

example (hw : IsPositiveForm w) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (D : V(n) →L[ℂ] V(d)) (hD : Function.Surjective D) :
    ∃ A : V(d) ≃L[ℂ] V(d), ∀ v, (∀ u, D u = 0 → w.val e z ![u, I • v] = 0) →
      ∀ u, w.val e z ![u, I • v] =
        ⟪euclideanModelEquiv d (A (D u)), euclideanModelEquiv d (A (D v))⟫_ℝ :=
  hw.exists_normalized_linear_submersion e hz D hD

example (hw : IsPositiveForm w) (Z : X → V(d)) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) (hh : ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hsub : Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z)) :
    ∃ A : V(d) ≃L[ℂ] V(d), ∀ v,
      (∀ u, fderiv ℂ ((A ∘ Z) ∘ e.val.symm) z u = 0 → w.val e z ![u, I • v] = 0) →
      w.val e z ![v, I • v] = ∑ j, ‖fderiv ℂ ((A ∘ Z) ∘ e.val.symm) z v j‖ ^ 2 :=
  hw.exists_normalized_submersion Z e hz hh hsub

example (hw : IsPositiveForm w) (Z : X → V(0)) (e : Chart n X) {z : V(n)}
    (hz : z ∈ e.val.target) :
    ∃ A : V(0) ≃L[ℂ] V(0), ∀ v,
      (∀ u, fderiv ℂ ((A ∘ Z) ∘ e.val.symm) z u = 0 → w.val e z ![u, I • v] = 0) →
      w.val e z ![v, I • v] = 0 := by
  have hh : ContDiffAt ℂ ω (Z ∘ e.val.symm) z := by
    rw [show Z ∘ e.val.symm = fun _ ↦ (0 : V(0)) from funext fun _ ↦ Subsingleton.elim _ _]
    exact contDiffAt_const
  obtain ⟨A, hA⟩ := hw.exists_normalized_submersion Z e hz hh
    (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  exact ⟨A, fun v hv ↦ (hA v hv).trans (Finset.sum_of_isEmpty _)⟩

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_normalized_linear_submersion
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_normalized_submersion
