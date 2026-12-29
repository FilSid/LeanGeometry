module

public import LeanGeometry.Geometry.Kahler.GradientPairing
public import LeanGeometry.Geometry.Kahler.RicciShrinker
public import LeanGeometry.Geometry.Kahler.Hamilton
import Mathlib.Tactic.Linarith

/-! # Directional bound for the real potential

The Hamilton quantity controls the derivative on any real unit-speed
curve. This step needs only the sign of the scalar curvature.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Bundle Manifold Filter
open scoped Manifold ContDiff Topology

attribute [local instance] realEuclideanModel_manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "J" => realEuclideanModel n
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Bound the squared derivative along a differentiable curve by its squared
speed times the squared norm of the gradient. -/
theorem IsPositiveForm.deriv_comp_sq_le (hw : IsPositiveForm w) (f : FunR)
    {γ : ℝ → X} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) J γ t) :
    (deriv (f ∘ γ) t) ^ 2 ≤ hw.gradientSq f (γ t) * realMetricAt w (γ t)
      (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) := by
  let e := achart V (γ t)
  let U : E := mfderiv 𝓘(ℝ) J γ t 1
  have hx : γ t ∈ e.val.source := mem_chart_source V (γ t)
  have hz := e.val.map_source hx
  have he : HasDerivAt (T ∘ e.val ∘ γ) U t := by
    have h := hγ.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h.hasDerivAt
  have hd : HasDerivAt (e.val ∘ γ) (S U) t := by
    have h := (S).hasFDerivAt.comp_hasDerivAt t he
    rw [← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp] at h
    exact h
  have hf := ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  have heq : f ∘ γ =ᶠ[𝓝 t] (f ∘ e.val.symm) ∘ e.val ∘ γ := by
    filter_upwards [hγ.continuousAt.eventually (e.val.open_source.eventually_mem hx)] with s hs
    simp only [Function.comp_apply, e.val.left_inv hs]
  rw [heq.deriv_eq, (hf.comp_hasDerivAt t hd).deriv, ← hw.chartGradient_pairing f e hz,
    realMetricAt_apply]
  exact hw.chartPairing_sq_le e hz _ _

variable [T3Space X] [PreconnectedSpace X] {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a : ℝ}

/-- A positive shift of the shrinker potential with the uniform directional
Hamilton bound on every smooth unit-speed curve. -/
theorem IsKahlerRicciShrinker.exists_positive_shift (hs : IsKahlerRicciShrinker w f a)
    (hR : ∀ x : X, 0 ≤ hs.positive.scalar x) :
    ∃ b : ℝ, (∀ y : X, 0 < f y + b) ∧ ∀ (γ : ℝ → X) (t : ℝ),
      MDifferentiableAt 𝓘(ℝ) J γ t →
      realMetricAt w (γ t) (mfderiv 𝓘(ℝ) J γ t 1) (mfderiv 𝓘(ℝ) J γ t 1) = 1 →
      (deriv (f ∘ γ) t) ^ 2 ≤ 2 * a * (f (γ t) + b) := by
  obtain ⟨C, hC⟩ := hs.positive.hamilton_identity hs.equation hs.holomorphic
  have ha := hs.scale_pos
  have h (x : X) : hs.positive.gradientSq f x < 2 * a * (f x + (C / (2 * a) + 1)) := by
    rw [← add_assoc, mul_add, mul_add, mul_div_cancel₀ _ (by positivity)]
    have hnonneg := hR x
    linarith only [hC x, hnonneg, ha]
  refine ⟨C / (2 * a) + 1, fun x ↦ ?_, ?_⟩
  · exact pos_of_mul_pos_right ((hs.positive.gradientSq_nonneg f x).trans_lt (h x)) (by positivity)
  intro γ t hγ hspeed
  have hu := hs.positive.deriv_comp_sq_le f hγ
  rw [hspeed, mul_one] at hu
  exact hu.trans (h _).le

end LeanGeometry.Kahler
