module

import LeanGeometry.Bridges.Kahler.RotatedGradientFlow
import LeanGeometry.Bridges.Kahler.RotatedGradientPairing
import Mathlib.Util.AssertNoSorry

/-! Exact types for the complete rotated gradient and its action on the Kähler form. -/

open LeanGeometry.Kahler KAWA Set
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "I" => 𝓘(ℂ, V)
local notation "J" => realEuclideanModel n
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X) (s : Set ℝ) :
    hw.IsRotatedGradientCurveOn f γ s ↔
      ∀ t ∈ s, ContinuousAt γ t ∧ ∀ e : Chart n X, γ t ∈ e.val.source →
        HasDerivAt (e.val ∘ γ) (Complex.I • hw.chartGradient f e (e.val (γ t))) t :=
  Iff.rfl

example (hw : IsPositiveForm w) (f χ : FunR) :
    IsSmoothChartField (fun e z ↦ χ (e.val.symm z) • (Complex.I • hw.chartGradient f e z)) :=
  hw.isSmoothChartField_scaled_rotated_gradient f χ

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (e q : Chart n X) {t c : ℝ} (hx : γ t ∈ e.val.source) (hy : γ t ∈ q.val.source)
    (hc : ContinuousAt γ t)
    (hd : HasDerivAt (e.val ∘ γ) (c • (Complex.I • hw.chartGradient f e (e.val (γ t)))) t) :
    HasDerivAt (q.val ∘ γ) (c • (Complex.I • hw.chartGradient f q (q.val (γ t)))) t :=
  hw.hasDerivAt_rotated_gradient_change f γ e q hx hy hc hd

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (e : Chart n X) {t c : ℝ} (hx : γ t ∈ e.val.source) (hc : ContinuousAt γ t)
    (hd : HasDerivAt (e.val ∘ γ) (c • (Complex.I • hw.chartGradient f e (e.val (γ t)))) t) :
    HasDerivAt (f ∘ γ) 0 t :=
  hw.hasDerivAt_potential_of_scaled_rotated_gradient f γ e hx hc hd

example (hw : IsPositiveForm w) (f : FunR) (γ : ℝ → X)
    (hγ : hw.IsRotatedGradientCurveOn f γ univ) (s t : ℝ) :
    f (γ s) = f (γ t) :=
  hγ.potential_eq s t

example [T2Space X] (hw : IsPositiveForm w) (f : FunR) (hp : IsProperMap f) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsRotatedGradientCurveOn f γ univ :=
  hw.exists_global_rotated_gradient_curve f hp x

example [T2Space X] (hw : IsPositiveForm w) (f : FunR)
    (hcurve : ∀ x : X, ∃ γ : ℝ → X, γ 0 = x ∧ hw.IsRotatedGradientCurveOn f γ univ) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ :=
  hw.exists_contMDiff_rotated_gradient_flow_of_complete f hcurve

example [T2Space X] (hw : IsPositiveForm w) (f : FunR) (hp : IsProperMap f)
    (ha : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (hw.chartGradient f e) z) :
    ∃ Φ : Flow ℝ X, ContMDiff (𝓘(ℝ).prod J) J ∞ (Function.uncurry Φ) ∧
      (∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ) ∧
      ∀ t, ContMDiff I I ω (Φ t) :=
  hw.exists_rotated_gradient_flow f hp ha

example {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y] {P : X → Y}
    (hP : ContMDiff I 𝓘(ℂ, Fin m → ℂ) ω P)
    (e : Chart n X) (q : Chart m Y) {z : V} (hz : z ∈ e.val.target)
    (hq : P (e.val.symm z) ∈ q.val.source) :
    ContDiffAt ℂ ω (q.val ∘ P ∘ e.val.symm) z :=
  contDiffAt_comp_charts hP e q hz hq

section Pairing

variable (hw : IsPositiveForm w) (f : C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsRotatedGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hsm : ContMDiff (𝓘(ℝ).prod (realEuclideanModel n)) (realEuclideanModel n) ∞
      (Function.uncurry Φ))
    (hh : ∀ t, ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Φ t))

include hw f hγ hsm hh

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ pullbackPairing w (Φ s) e z u v) 0 t :=
  hw.hasDerivAt_pullbackPairing_of_rotated_gradient_flow f Φ hγ hsm hh e hz u v t

example (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (u v : V) (t : ℝ) :
    pullbackPairing w (Φ t) e z u v = w.val e z ![u,v] :=
  hw.pullbackPairing_eq_of_rotated_gradient_flow f Φ hγ hsm hh e hz u v t

end Pairing

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsRotatedGradientCurveOn
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.isSmoothChartField_scaled_rotated_gradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_rotated_gradient_change
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_potential_of_scaled_rotated_gradient
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.IsRotatedGradientCurveOn.potential_eq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_global_rotated_gradient_curve
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_contMDiff_rotated_gradient_flow_of_complete
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.exists_rotated_gradient_flow
assert_no_sorry LeanGeometry.Kahler.contDiffAt_comp_charts
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.hasDerivAt_pullbackPairing_of_rotated_gradient_flow
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.pullbackPairing_eq_of_rotated_gradient_flow
