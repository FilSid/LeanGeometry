module

public import LeanGeometry.Geometry.Kahler.RicciDensity
public import LeanGeometry.Geometry.Kahler.ConeFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Backward evolution of a shrinking Kähler metric

The constant scalar curvature argument of Xu–Zhang, Corollary 1.4.
We use the two differential identities along the flow, keeping the soliton
scale and the additive normalization of the potential arbitrary.
-/

public section

namespace LeanGeometry.Kahler

open KAWA Real Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
  {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; 𝓘(ℝ, ℝ), ℝ⟯} {a c : ℝ}

/-- If the potential has affine evolution along each orbit, its complex Hessian
scales exponentially. The additive shift disappears on taking the Hessian. -/
theorem localDDC_flow_eq_smul (Φ : Flow ℝ X) (ha : 0 < a)
    (hd : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * a * f (Φ t x) - c) t)
    (t : ℝ) (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) :
    localDDC (f ∘ Φ t ∘ e.val.symm) z = exp (2 * a * t) • (ddC n X f).val e z := by
  have h (x : X) (s : ℝ) :
      HasDerivAt (fun u ↦ f (Φ u x) - c / (2 * a))
        (2 * a * (f (Φ s x) - c / (2 * a))) s := by
    rw [mul_sub, mul_div_cancel₀ _ (mul_pos zero_lt_two ha).ne']
    exact (hd x s).sub_const _
  have he : f ∘ Φ t ∘ e.val.symm =
      fun y ↦ (1 - exp (2 * a * t)) * (c / (2 * a)) +
        (exp (2 * a * t) • (f ∘ e.val.symm)) y := by
    funext y
    have hh := Φ.eq_exp_mul_of_hasDerivAt (f := fun x ↦ f x - c / (2 * a)) h
      (e.val.symm y) t
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hh]
  rw [he, localDDC_const_add _ (exp (2 * a * t) • (f ∘ e.val.symm)), ddC_apply _ e hz]
  exact extDeriv_dC_smul _ _ _

/-- The backward limit argument only needs the value on a fixed complex
line. This version also applies when the pullback is computed in a
different target chart at each time. -/
theorem IsPositiveForm.ricci_nonneg_of_pairing (hw : IsPositiveForm w)
    (ha : 0 < a) (heq : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hd : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * a * f (Φ t x) - c) t)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ)
    (q : ℝ → ℝ) (h₀ : q 0 = w.val e z ![v, Complex.I • v]) (hb : ∀ t, 0 ≤ q t)
    (hevol : ∀ t, HasDerivAt q
      (2 * localDDC (f ∘ Φ t ∘ e.val.symm) z ![v, Complex.I • v]) t) :
    (∀ t, a * q t = hw.ricci.val e z ![v, Complex.I • v] +
      exp (2 * a * t) * (ddC n X f).val e z ![v, Complex.I • v]) ∧
      0 ≤ hw.ricci.val e z ![v, Complex.I • v] := by
  let H := (ddC n X f).val e z ![v, Complex.I • v]
  let R := hw.ricci.val e z ![v, Complex.I • v]
  have hinit : R + H = a * q 0 := by
    rw [h₀]
    exact congrArg (fun u : ↥(closedForms n X) ↦ u.val e z ![v, Complex.I • v]) heq
  have hder (t : ℝ) :
      HasDerivAt (fun s ↦ a * q s - exp (2 * a * s) * H) 0 t := by
    have hdq : HasDerivAt q (2 * (exp (2 * a * t) * H)) t := by
      have hh := hevol t
      rw [localDDC_flow_eq_smul Φ ha hd t e hz, ContinuousAlternatingMap.smul_apply] at hh
      exact hh
    convert (hdq.const_mul a).sub (((hasDerivAt_id' t).const_mul (2 * a)).exp.mul_const H)
      using 1
    ring
  have hform (t : ℝ) : a * q t = R + exp (2 * a * t) * H := by
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hder s).differentiableAt)
      (fun s ↦ (hder s).deriv) t 0
    rw [mul_zero, exp_zero, one_mul] at hconst
    linarith only [hinit, hconst]
  refine ⟨hform, ?_⟩
  have hlim : Tendsto (fun t ↦ R + exp t * H) atBot (𝓝 R) := by
    simpa only [zero_mul, add_zero] using (tendsto_exp_atBot.mul_const H).const_add R
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun t ↦ ?_
  have ht := hform (t / (2 * a))
  rw [mul_div_cancel₀ _ (mul_pos zero_lt_two ha).ne'] at ht
  rw [← ht]
  exact mul_nonneg ha.le (hb _)

/-- Integrate the metric evolution on each complex line. Positivity at
arbitrarily negative times then gives nonnegativity of the Ricci form.
The family `b` represents the unscaled pullbacks of the initial metric. -/
theorem IsPositiveForm.ricci_nonneg_of_flow (hw : IsPositiveForm w)
    (ha : 0 < a) (heq : hw.ricci + ddC n X f = a • w)
    (Φ : Flow ℝ X) (hd : ∀ x t, HasDerivAt (fun s ↦ f (Φ s x)) (2 * a * f (Φ t x) - c) t)
    (b : ℝ → ↥(closedForms n X)) (h₀ : b 0 = w) (hb : ∀ t, IsPositiveForm (b t))
    (hevol : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v : Fin n → ℂ, ∀ t,
      HasDerivAt (fun s ↦ (b s).val e z ![v, Complex.I • v])
        (2 * localDDC (f ∘ Φ t ∘ e.val.symm) z ![v, Complex.I • v]) t)
    (e : Chart n X) {z : Fin n → ℂ} (hz : z ∈ e.val.target) (v : Fin n → ℂ) :
    (∀ t, a * (b t).val e z ![v, Complex.I • v] = hw.ricci.val e z ![v, Complex.I • v] +
      exp (2 * a * t) * (ddC n X f).val e z ![v, Complex.I • v]) ∧
      0 ≤ hw.ricci.val e z ![v, Complex.I • v] := by
  refine hw.ricci_nonneg_of_pairing ha heq Φ hd e hz v
    (fun t ↦ (b t).val e z ![v, Complex.I • v]) (by rw [h₀]) ?_ (hevol e z hz v)
  intro t
  by_cases hv : v = 0
  · subst v
    exact ((b _).val e z).map_coord_zero (0 : Fin 2) rfl |>.ge
  exact (hb _ e z hz v hv).le

end LeanGeometry.Kahler
