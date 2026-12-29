module

import LeanGeometry.Geometry.Kahler.HermitianFlatCoordinates
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Matrix
open scoped ComplexOrder InnerProductSpace

example {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]
    {H : Matrix ι ι 𝕜} (hH : H.PosDef) (J : (κ → 𝕜) →ₗ[𝕜] (ι → 𝕜))
    (hJ : Function.Injective J) :
    ∃ A : (κ → 𝕜) ≃L[𝕜] (κ → 𝕜), ∀ u v, star (J u) ⬝ᵥ (H *ᵥ J v) = star (A u) ⬝ᵥ A v :=
  exists_equiv_of_posDef_pullback hH J hJ

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V(" k ")" => (Fin k → ℂ)

example (hw : IsPositiveForm w) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (J : V(d) →L[ℂ] V(n)) (hJ : Function.Injective J) :
    ∃ A : V(d) ≃L[ℂ] V(d),
      (∀ u v, w.val e z ![J u, I • J v] =
        ⟪euclideanModelEquiv d (A u), euclideanModelEquiv d (A v)⟫_ℝ) ∧
      ∀ u, w.val e z ![J u, I • J u] = ∑ i, ‖A u i‖ ^ 2 :=
  hw.exists_euclidean_coordinates e hz J hJ

example (hw : IsPositiveForm w) (e : Chart n X) {z : V(n)} (hz : z ∈ e.val.target)
    (J : V(0) →L[ℂ] V(n)) :
    ∃ A : V(0) ≃L[ℂ] V(0), ∀ u, w.val e z ![J u, I • J u] = ∑ i, ‖A u i‖ ^ 2 := by
  obtain ⟨A, _, h⟩ := hw.exists_euclidean_coordinates e hz J (fun _ _ _ ↦ Subsingleton.elim _ _)
  exact ⟨A, h⟩

assert_no_sorry LeanGeometry.Kahler.exists_equiv_of_posDef_pullback
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_euclidean_coordinates
