module

public import LeanGeometry.Geometry.Kahler.GradientTrajectory
public import LeanGeometry.Geometry.Kahler.FiberVarianceField
import LeanGeometry.Geometry.Kahler.GradientCartan
import Mathlib.Analysis.Calculus.MeanValue

/-! # Trajectories of the rotated Kähler gradient

In each holomorphic chart the rotated velocity is multiplication by i.
Such trajectories stay in a level of the potential.
-/

public section
namespace LeanGeometry.Kahler.IsPositiveForm

open KAWA Filter Set Complex
open scoped ContDiff Manifold Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

/-- The equation of the rotated gradient in all holomorphic charts
through the trajectory at each time in the given set. -/
@[expose] def IsRotatedGradientCurveOn (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ContinuousAt γ t ∧ ∀ e : Chart n X, γ t ∈ e.val.source →
    HasDerivAt (e.val ∘ γ) (I • hw.chartGradient f e (e.val (γ t))) t

/-- A rotated gradient times a smooth real weight is a smooth chart field. -/
theorem isSmoothChartField_scaled_rotated_gradient (hw : IsPositiveForm w) (f χ : FunR) :
    IsSmoothChartField (fun e z ↦ χ (e.val.symm z) • (I • hw.chartGradient f e z)) where
  smooth e z hz := (smooth_in_chart χ e hz).smul
    ((contDiffAt_const (c := I)).smul (hw.chartGradient_smooth f e hz))
  change e q z hz hx := by
    rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul,
      hw.chartGradient_change f e q hz hx, q.val.left_inv hx]

/-- The rotated gradient equation, with any real scalar multiplier at
the current point, transfers between holomorphic charts. -/
theorem hasDerivAt_rotated_gradient_change (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (e q : Chart n X) {t c : ℝ} (hx : γ t ∈ e.val.source) (hy : γ t ∈ q.val.source)
    (hc : ContinuousAt γ t)
    (hd : HasDerivAt (e.val ∘ γ) (c • (I • hw.chartGradient f e (e.val (γ t)))) t) :
    HasDerivAt (q.val ∘ γ) (c • (I • hw.chartGradient f q (q.val (γ t)))) t := by
  have hz := e.val.map_source hx
  have hq : e.val.symm (e.val (γ t)) ∈ q.val.source := by rwa [e.val.left_inv hx]
  have hD := (chart_change_contDiffAt e q hz hq).differentiableAt (by simp)
  have h := (hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hd
  change HasDerivAt _ (fderiv ℂ (q.val ∘ e.val.symm) (e.val (γ t))
    (c • (I • hw.chartGradient f e (e.val (γ t))))) t at h
  rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul,
    hw.chartGradient_change f e q hz hq, e.val.left_inv hx] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem hx)] with s hs
  simp only [Function.comp_apply, e.val.left_inv hs]

/-- A real multiple of the rotated gradient has zero derivative on the
potential. Only the velocity at the indicated time is needed. -/
theorem hasDerivAt_potential_of_scaled_rotated_gradient (hw : IsPositiveForm w)
    (f : FunR) (γ : ℝ → X) (e : Chart n X) {t c : ℝ} (hx : γ t ∈ e.val.source)
    (hc : ContinuousAt γ t)
    (hd : HasDerivAt (e.val ∘ γ) (c • (I • hw.chartGradient f e (e.val (γ t)))) t) :
    HasDerivAt (f ∘ γ) 0 t := by
  have hf := (smooth_in_chart f e (e.val.map_source hx)).differentiableAt (by simp)
  have h := hf.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_smul, hw.chartGradient_rotated_zero f e (e.val.map_source hx), smul_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.val.open_source.eventually_mem hx)] with r hr
  simp only [Function.comp_apply, e.val.left_inv hr]

/-- The potential is constant along any global rotated-gradient trajectory. -/
theorem IsRotatedGradientCurveOn.potential_eq {hw : IsPositiveForm w} {f : FunR}
    {γ : ℝ → X} (hγ : hw.IsRotatedGradientCurveOn f γ univ) (s t : ℝ) : f (γ s) = f (γ t) := by
  have h (r : ℝ) : HasDerivAt (f ∘ γ) 0 r := by
    obtain ⟨hr, hv⟩ := hγ r trivial
    let e := achart V (γ r)
    have he : γ r ∈ e.val.source := mem_chart_source V (γ r)
    exact hw.hasDerivAt_potential_of_scaled_rotated_gradient f γ e (c := 1) he hr
      (by simpa only [one_smul] using hv e he)
  exact is_const_of_deriv_eq_zero (fun r ↦ (h r).differentiableAt) (fun r ↦ (h r).deriv) s t

end LeanGeometry.Kahler.IsPositiveForm
