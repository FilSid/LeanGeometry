module

import LeanGeometry.Geometry.Kahler.HarmonicBochner
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler
open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w)
    (u U : FunR) (hU : ∀ x, U x = hw.gradientSq u x)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    let W := hw.chartRealGradient u e
    let H := chartRealCovDeriv w e W
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient U e) y).toLinearMap =
      2 * (LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) +
        chartRealMetric hw.ricci e y (W y) (W y) +
        fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y (W y)) :=
  hw.chartRealCovDeriv_trace_gradientSq u U hU e hy

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (hharm : ∀ᶠ z in 𝓝 y,
      LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) z).toLinearMap = 0)
    (hm : IsLocalMax (hw.gradientSq u ∘ e.val.symm) (S y))
    (hR : let v := hw.chartRealGradient u e y
          0 ≤ chartRealMetric hw.ricci e y v v) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 :=
  hw.chartRealCovDeriv_gradient_eq_zero_of_harmonic u e hy hharm hm hR

example (hw : IsPositiveForm w)
    (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {h : V → ℂ} (hhol : ContDiffAt ℂ 2 h (S y))
    (hu : u ∘ e.val.symm =ᶠ[𝓝 (S y)] fun z ↦ (h z).re) :
    LinearMap.trace ℝ E (chartRealCovDeriv w e (hw.chartRealGradient u e) y).toLinearMap = 0 :=
  hw.chartRealCovDeriv_gradient_trace_eq_zero_of_re u e hy hhol hu

example (hw : IsPositiveForm w) (u : FunR) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {h : V → ℂ} (hhol : ContDiffAt ℂ 2 h (S y))
    (hu : u ∘ e.val.symm =ᶠ[𝓝 (S y)] fun z ↦ (h z).re)
    (hm : IsLocalMax (hw.gradientSq u ∘ e.val.symm) (S y))
    (hR : let v := hw.chartRealGradient u e y
          0 ≤ chartRealMetric hw.ricci e y v v) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 :=
  hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt u e hy hhol hu hm hR

example (hw : IsPositiveForm w) (u : FunR) (h : X → ℂ)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (hu : ∀ x, u x = (h x).re) (hconst : ∃ c : ℝ, ∀ x, hw.gradientSq u x = c)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, Complex.I • v])
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 :=
  hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic u h hhol hu hconst hR e hy

-- A pulled-back imaginary coordinate uses the real-part theorem after rotation.
example {d : ℕ} (hw : IsPositiveForm w) (u : FunR) (h : X → Fin d → ℂ)
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (h ∘ e.val.symm) z)
    (i : Fin d) (hu : ∀ x, u x = (h x i).im) (hconst : ∃ c : ℝ, ∀ x, hw.gradientSq u x = c)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, Complex.I • v])
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) :
    chartRealCovDeriv w e (hw.chartRealGradient u e) y = 0 := by
  refine hw.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic u (fun x ↦ -Complex.I * h x i)
    (fun f z hz ↦ contDiffAt_const.mul (contDiffAt_pi.mp (hhol f z hz) i)) ?_ hconst hR e hy
  intro x
  rw [hu, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_trace_gradientSq
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_harmonic
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_trace_eq_zero_of_re
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphicAt
assert_no_sorry
  LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_gradient_eq_zero_of_re_holomorphic
