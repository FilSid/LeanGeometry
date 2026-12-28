module

public import LeanGeometry.Geometry.Kahler.Hamilton
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Tactic.FinCases

/-!
# Infinitesimal invariance of Ricci at constant scalar curvature

The affine energy identity determines the contraction of ddᶜf with
the gradient. The corresponding Ricci contraction is zero. Closedness
then gives the full infinitesimal invariance without choosing a flow.
-/

public section
namespace LeanGeometry.Kahler.IsKahlerRicciShrinker

open KAWA Complex Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] [PreconnectedSpace X]
  {w : ↥(closedForms n X)} {f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯} {a s : ℝ}

local notation "V" => (Fin n → ℂ)

/-- The soliton vector field belongs to the kernel of the Ricci form. -/
theorem ricci_gradient_eq_zero (hs : IsKahlerRicciShrinker w f a)
    (hc : ∀ x, hs.positive.scalar x = s)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) :
    hs.positive.ricci.val e z ![hs.positive.chartGradient f e z, v] = 0 := by
  obtain ⟨c,hc'⟩ := hs.affine_gradientSq hc
  let A := hs.positive.chartGradient f e
  let F := f ∘ e.val.symm
  have hF : ContDiffAt ℝ 2 F z := (smooth_in_chart f e hz).of_le (by simp)
  have hq := (hF.differentiableAt two_ne_zero).const_smul a
  have hA := (hs.holomorphic e z hz).differentiableAt (by simp)
  have hi : ∀ᶠ y in 𝓝 z, fderiv ℝ F y (I • A y) = 2 * (0 : ℂ).im := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    rw [zero_im, mul_zero]
    exact hs.positive.chartGradient_rotated_zero f e hy
  have hzero : HasFDerivAt (fun y ↦ fderiv ℝ F y (A y) + 2 * (0 : ℂ).re - 2 * (a • F) y)
      (0 : V →L[ℝ] ℝ) z := by
    apply (hasFDerivAt_const (-c) z).congr_of_eventuallyEq
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    have hh := hc' (e.val.symm y)
    rw [hs.positive.gradientSq_apply f e hy, hs.positive.chartGradient_pairing f e hy] at hh
    simp only [zero_re, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, F, A, hh,
      Function.comp_apply]
    ring
  have hb := (hasFDerivAt_zero_iff_of_rotated_identity (J := fun _ ↦ 0) hF hq hA
    (differentiableAt_const _) hi).mp hzero
  have hb' (u : V) :
      (ddC n X f).val e z ![A z,I • u] = a * w.val e z ![A z,I • u] := by
    have h := hb u
    rw [fderiv_const_smul_field] at h
    rw [ddC_apply f e hz, hs.positive.chartGradient_pairing f e hz]
    exact h
  have he := hb' (-I • v)
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at he
  have hx : hs.positive.ricci.val e z ![A z,v] + (ddC n X f).val e z ![A z,v] =
      a * w.val e z ![A z,v] :=
    congrArg (fun b : ↥(closedForms n X) ↦ b.val e z ![A z,v]) hs.equation
  exact add_right_cancel (hx.trans (by rw [he, zero_add]))

/-- Lie derivative of the Ricci form along the gradient, in each chart. -/
theorem ricci_cartan (hs : IsKahlerRicciShrinker w f a) (hc : ∀ x, hs.positive.scalar x = s)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) :
    let U := hs.positive.chartGradient f e
    let R := hs.positive.ricci.val e
    0 = fderiv ℝ R z (U z) ![u,v] + R z ![fderiv ℝ U z u,v] + R z ![u,fderiv ℝ U z v] := by
  intro U R
  have hU : DifferentiableAt ℝ U z :=
    (hs.positive.chartGradient_smooth f e hz).differentiableAt (by simp)
  have he : (0 : ↥(smoothOneForms n X)).val e =ᶠ[𝓝 z] fun y ↦ (R y).curryLeft (U y) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    refine ContinuousAlternatingMap.ext fun p ↦ ?_
    have hp : p = ![p 0] := by funext i; fin_cases i; rfl
    rw [hp]
    exact (hs.ricci_gradient_eq_zero hc e hy (p 0)).symm
  have h := chart_cartan_identity hs.positive.ricci 0 e hz hU he u v
  rw [← exteriorDerivative_apply _ e hz, map_zero] at h
  exact h

end LeanGeometry.Kahler.IsKahlerRicciShrinker
