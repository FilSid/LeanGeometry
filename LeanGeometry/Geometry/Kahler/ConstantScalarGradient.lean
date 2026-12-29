module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import LeanGeometry.Geometry.Kahler.RicciShrinker
import LeanGeometry.Geometry.Kahler.GradientComposition
import LeanGeometry.Geometry.Kahler.HorizontalBackwardEndpoint
import LeanGeometry.Geometry.Kahler.HorizontalTranslationLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Completeness of a gradient with affine squared norm

The Hamilton identity in the proof of Xu–Zhang Corollary 1.4 has this form.
Completeness uses no curvature sign or holomorphicity of the gradient.
For nonzero slope we normalize the potential and rescale time. For zero
slope the speed is constant.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- Scalar chain rule for a real gradient, assuming the composition identity
only in a neighborhood of the point under consideration. -/
theorem chartGradient_comp_of_eventuallyEq (hw : IsPositiveForm w) (f p : FunR)
    {g : ℝ → ℝ} {d : ℝ} (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (he : ⇑p =ᶠ[𝓝 (e.val.symm z)] g ∘ f) (hd : HasDerivAt g d (f (e.val.symm z))) :
    hw.chartGradient p e z = d • hw.chartGradient f e z := by
  have h := hd.comp_hasFDerivAt z
    ((smooth_in_chart f e hz).differentiableAt (by simp)).hasFDerivAt
  have hdc : (globalDC n X p).val e z = d • (globalDC n X f).val e z := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [ContinuousAlternatingMap.smul_apply, globalDC_apply p e hz, globalDC_apply f e hz,
      (he.comp_tendsto (e.val.continuousAt_symm hz).tendsto).fderiv_eq, Function.comp_assoc,
      h.fderiv, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  unfold chartGradient
  rw [hdc, map_smul, smul_comm (2 : ℝ)]

/-- A real gradient with squared speed affine in its potential has trajectories
defined for all real times on a complete metric, for either sign of the slope. -/
theorem exists_global_gradient_curve_of_affine_gradientSq [T3Space X]
    (hw : IsPositiveForm w) (hc : IsCompleteMetric w) (f : FunR) {a c : ℝ}
    (hid : ∀ x, hw.gradientSq f x = 2 * a * f x - c) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsGradientCurveOn f γ univ := by
  by_cases ha : a = 0
  · apply hw.exists_global_gradient_curve_of_bounded hc f (B := -c) _ x
    intro y
    rw [hid, ha, mul_zero, zero_mul, zero_sub]
  let p : FunR := a⁻¹ • (f - ContMDiffMap.const (c / (2 * a)))
  let g := fun s : ℝ ↦ a⁻¹ * (s - c / (2 * a))
  have he (y : X) : ⇑p =ᶠ[𝓝 y] g ∘ f := EventuallyEq.refl _ _
  have hd (y : X) : HasDerivAt g a⁻¹ (f y) := by
    simpa only [mul_one] using
      ((hasDerivAt_id' (f y)).sub_const (c / (2 * a))).const_mul a⁻¹
  have hp (y : X) : hw.gradientSq p y = 2 * p y := by
    rw [← hw.gradientPair_self, hw.gradientPair_comp_left f p p (he y) (hd y),
      hw.gradientPair_comm f p, hw.gradientPair_comp_left f f p (he y) (hd y),
      hw.gradientPair_self, hid, (he y).eq_of_nhds, Function.comp_apply]
    unfold g
    field_simp
  obtain ⟨γ,h₀,hγ⟩ := hw.exists_global_gradient_curve_of_gradientSq hc p hp x
  refine ⟨fun t ↦ γ (a * t), by simp only [mul_zero, h₀], ?_⟩
  intro t _
  have ht : HasDerivAt (fun s ↦ a * s) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  obtain ⟨hcont, hvel⟩ := hγ (a * t) trivial
  refine ⟨hcont.comp ht.continuousAt, fun e hx ↦ ?_⟩
  have h := (hvel e hx).scomp t ht
  rw [hw.chartGradient_comp_of_eventuallyEq f p e (e.val.map_source hx) (he _) (hd _),
    smul_inv_smul₀ ha] at h
  exact h

end LeanGeometry.Kahler.IsPositiveForm
