module

import LeanGeometry.Geometry.Kahler.HorizontalSubmersion
import Mathlib.Util.AssertNoSorry

/-! # Horizontal lift and gradient length in Xu–Zhang Lemmas 3.7–3.8 -/

open LeanGeometry.Kahler LinearMap
open scoped RealInnerProductSpace

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] E) (K : F ≃ₗᵢ[ℝ] F) {L : E →ₗ[ℝ] F} {P : Module.End ℝ E}
    (hs : Function.Surjective L) (hJ : ∀ x, L (J x) = K (L x))
    (hα : ∀ x y, ⟪K (L x), L y⟫ = ⟪J (P x), y⟫) (hp : P * P = P)
    {v : E} {G : ℝ} (hG : ⟪v, P v⟫ = 2 * G) :
    LinearMap.ker P = LinearMap.ker L ∧ (∀ x, P (J x) = J (P x)) ∧
      (∃ e : LinearMap.range P ≃ₗᵢ[ℝ] F, ∀ x, e x = L x) ∧ ‖P v‖ ^ 2 = 2 * G := by
  obtain ⟨hP, hcomm, hker, he⟩ := horizontal_isometry_of_pullback J K hs hJ hα hp
  refine ⟨hker, hcomm, he, ?_⟩
  have hid : P (P v) = P v := congrArg (fun T : Module.End ℝ E ↦ T v) hp
  rw [← real_inner_self_eq_norm_sq, hP v (P v), hid, hG]

assert_no_sorry LeanGeometry.Kahler.horizontal_isometry_of_pullback
