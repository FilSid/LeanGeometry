module

import LeanGeometry.Geometry.Kahler.HorizontalBochner
import Mathlib.Util.AssertNoSorry

/-! # Bochner identities with an actual orthogonal projection of rank 2d -/

open LeanGeometry.Kahler LinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ}

example {H : Module.End ℝ E} (J : E ≃ₗᵢ[ℝ] E) (hH : H.IsSymmetric)
    (U : Submodule ℝ E) (hd : Module.finrank ℝ U = 2 * d)
    (havg : ∀ x y, (⟪H x, y⟫ + ⟪H (J x), J y⟫) / 2 = ⟪U.starProjection x, y⟫)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hB : trace ℝ E (H * H) + ρ = 2 * d) :
    H = U.starProjection.toLinearMap ∧ ρ = 0 := by
  have hp : IsProj U U.starProjection.toLinearMap :=
    ⟨U.starProjection_apply_mem, fun _ hx ↦ U.starProjection_eq_self_iff.mpr hx⟩
  have hmul : U.starProjection.toLinearMap * U.starProjection.toLinearMap =
      U.starProjection.toLinearMap :=
    LinearMap.ext fun x ↦ hp.map_id _ (hp.map_mem x)
  refine eq_projection_of_bochner J hH hmul
    havg hρ ?_
  rw [hp.trace, hd, Nat.cast_mul, Nat.cast_ofNat, hB]

example {u : Fin (2 * d) → E} {A : Fin (2 * d) → Module.End ℝ E}
    {R : Fin (2 * d) → ℝ} {Q : E →ₗ[ℝ] Module.End ℝ E}
    (U : Submodule ℝ E) (hQ : ∀ x, (Q x).IsSymmetric)
    (hproj : ∀ x y, Q x (U.starProjection y) + U.starProjection (Q x y) = Q x y)
    (hframe : ∀ x i, Q x (u i) + U.starProjection (A i x) = A i x)
    (hspan : Submodule.span ℝ (Set.range u) = U)
    (hA : ∀ i, (A i).IsSymmetric) (hR : ∀ i, 0 ≤ R i)
    (hB : ∀ i, trace ℝ E (A i * A i) + R i = 0) :
    Q = 0 ∧ ∀ i, A i = 0 ∧ R i = 0 := by
  refine parallel_projection_of_bochner U.starProjection_isSymmetric hQ hproj hframe ?_ hA hR hB
  rw [hspan]
  rintro _ ⟨y, rfl⟩
  exact U.starProjection_apply_mem y

assert_no_sorry LeanGeometry.Kahler.eq_projection_of_bochner
assert_no_sorry LeanGeometry.Kahler.parallel_projection_of_bochner
