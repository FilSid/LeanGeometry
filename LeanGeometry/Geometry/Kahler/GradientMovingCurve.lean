module

public import LeanGeometry.Geometry.Kahler.PrimitiveVelocity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # A rescaled potential along a curve with variable flow time

The time derivative of the unscaled potential is already a spatial
derivative in the gradient direction. Thus along a moving curve there is
just one spatial derivative to estimate, in the sum of the two velocities.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open Filter Set KAWA Real
open scoped Topology Manifold ContDiff

private theorem hasDerivAt_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → ℝ} {s : ℝ → ℝ} {γ : ℝ → E} {v : E} {t r c : ℝ}
    (hs : HasDerivAt s r t) (hγ : HasDerivAt γ v t)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (s t, γ t))
    (ht : HasDerivAt (fun u ↦ F u (γ t)) c (s t))
    (hx : DifferentiableAt ℝ (F (s t)) (γ t)) :
    HasDerivAt (fun u ↦ F (s u) (γ u)) (r * c + fderiv ℝ (F (s t)) (γ t) v) t := by
  let D := fderiv ℝ (Function.uncurry F) (s t, γ t)
  have h₁ : D (1, 0) = c := by
    have h := hF.hasFDerivAt.comp_hasDerivAt (s t)
      ((hasDerivAt_id' (s t)).prodMk (hasDerivAt_const (s t) (γ t)))
    exact h.unique ht
  have h₂ : D (0, v) = fderiv ℝ (F (s t)) (γ t) v :=
    (hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const _ (s t)).prodMk hγ)).unique
      (hx.hasFDerivAt.comp_hasDerivAt t hγ)
  have h := hF.hasFDerivAt.comp_hasDerivAt t (hs.prodMk hγ)
  change HasDerivAt (fun u ↦ F (s u) (γ u)) (D (r, v)) t at h
  rwa [show (r,v) = r • ((1,0) : ℝ × E) + (0,v) by ext <;> simp, map_add, map_smul,
    h₁, h₂, smul_eq_mul] at h

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- A chain rule for arbitrary flow time along a chart curve.
The spatial velocity acquires the gradient times the derivative of the clock. -/
theorem hasDerivAt_rescaled_potential_curve (hw : IsPositiveForm w) (f : FunR)
    (Φ : Flow ℝ X) (hΦ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (a b : ℝ) (e : Chart n X) {s : ℝ → ℝ} {γ : ℝ → V} {v : V} {t r : ℝ}
    (hs : HasDerivAt s r t) (hγ : HasDerivAt γ v t) (hz : γ t ∈ e.val.target)
    (hreg : ∀ q : Chart n X, Φ (s t) (e.val.symm (γ t)) ∈ q.val.source →
      let P := fun u ↦ q.val ∘ Φ u ∘ e.val.symm
      ContDiffAt ℂ 2 (P (s t)) (γ t) ∧ ContDiffAt ℝ 2 (Function.uncurry P) (s t, γ t)) :
    let F (u : ℝ) (y : V) := exp (-2 * a * u) * (f (Φ u (e.val.symm y)) + b)
    let Q := hw.chartGradient f e (γ t)
    HasDerivAt (fun u ↦ F (s u) (γ u))
      (fderiv ℝ (F (s t)) (γ t) (v + r • Q) - r * (2 * a * F (s t) (γ t))) t := by
  intro F Q
  obtain ⟨hx, hD, ht⟩ := hw.rescaled_potential_derivative f Φ hΦ a b (s t) e hz
    (fun q hq ↦ (hreg q hq).1)
  rw [← hD Q] at ht
  rw [map_add, map_smul, smul_eq_mul, show ∀ A B C : ℝ,
    A + r * B - r * C = r * (B - C) + A by intros; ring]
  refine hasDerivAt_joint hs hγ ?_ ht (hx.differentiableAt two_ne_zero)
  let x := (s t, γ t)
  let q := achart V (Φ x.1 (e.val.symm x.2))
  let H (p : ℝ × V) := Φ p.1 (e.val.symm p.2)
  let P := q.val ∘ H
  have hq : H x ∈ q.val.source := mem_chart_source _ _
  have hc : ContinuousAt H x :=
    Φ.cont'.continuousAt.comp
      (continuousAt_fst.prodMk ((e.val.continuousAt_symm (show x.2 ∈ e.val.target from hz)).comp continuousAt_snd))
  have hd : DifferentiableAt ℝ P x := (hreg q hq).2.differentiableAt two_ne_zero
  have hf := ((smooth_in_chart f q (q.val.map_source hq)).differentiableAt
    (by simp)).comp x hd
  have ha : DifferentiableAt ℝ (fun p : ℝ × V ↦ exp (-2 * a * p.1)) x :=
    (differentiableAt_fst.const_mul _).exp
  apply (ha.mul (hf.add_const b)).congr_of_eventuallyEq
  filter_upwards [hc.eventually (q.val.open_source.eventually_mem hq)] with y hy
  exact congrArg (fun z ↦ exp (-2 * a * y.1) * (f z + b)) (q.val.left_inv hy).symm

end LeanGeometry.Kahler.IsPositiveForm
