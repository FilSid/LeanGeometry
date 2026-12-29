module

import LeanGeometry.Geometry.Kahler.HomogeneousDifferential
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Set Matrix
open scoped ContDiff Manifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

example (hw : IsPositiveForm w) (f : FunR) (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {a b : ℝ} (hb : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    f (Φ t x) + b ≤ Real.exp (2 * a * t) * (f x + b) :=
  hw.potential_le_exp_mul f Φ hγ hb x ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.potential_le_exp_mul

example (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    {h : X → ℂ} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) {l : ℝ}
    (hl : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (l : ℂ) * h (e.val.symm z))
    (t : ℝ) (x : X) : h (Φ t x) = (Real.exp (l * t) : ℂ) * h x :=
  hw.homogeneous_flow_eq Φ hγ hh hl t x

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.homogeneous_flow_eq

example (hw : IsPositiveForm w) {f : FunR} (Φ : Flow ℝ X)
    (hγ : ∀ x, hw.IsGradientCurveOn f (fun t ↦ Φ t x) univ)
    (hΦ : ∀ (t : ℝ) (e q : Chart n X) z, z ∈ e.val.target →
      Φ t (e.val.symm z) ∈ q.val.source → DifferentiableAt ℂ (q.val ∘ Φ t ∘ e.val.symm) z)
    {h : X → ℂ} (hh : ∀ (e : Chart n X) z, z ∈ e.val.target →
      DifferentiableAt ℂ (h ∘ e.val.symm) z) {a b l C : ℝ} (ha : 0 < a) (hl : a ≤ l)
    (hwgt : ∀ (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (h ∘ e.val.symm) z (hw.chartGradient f e z) = (l : ℂ) * h (e.val.symm z))
    (hpos : ∀ x, 0 ≤ f x + b) (hb : ∀ x, hw.gradientSq f x ≤ 2 * a * (f x + b))
    (hC : 0 ≤ C) (hd : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v,
      ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤ C * (f (e.val.symm z) + b) ^ (l / a - 1) *
        (star v ⬝ᵥ (metricMatrix w e z *ᵥ v)).re)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target) (v : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖fderiv ℂ (h ∘ e.val.symm) z v‖ ^ 2 ≤ C * (f (e.val.symm z) + b) ^ (l / a - 1) *
      (star v ⬝ᵥ (rescaledMetricMatrix w Φ a e z t *ᵥ v)).re :=
  hw.homogeneous_differential_le Φ hγ hΦ hh ha hl hwgt hpos hb hC hd e hz v ht

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.homogeneous_differential_le
