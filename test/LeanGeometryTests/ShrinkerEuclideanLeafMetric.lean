module

import LeanGeometry.Bridges.Kahler.HorizontalEuclidean
import LeanGeometry.Geometry.Kahler.EuclideanLeafMetric
import Mathlib.Util.AssertNoSorry

/-! The affine horizontal leaf has the radial Hessian and straight line
equation in its real Euclidean model. -/

open LeanGeometry.Kahler
open KAWA Matrix Set Complex
open scoped ContDiff Manifold RealInnerProductSpace

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T3Space X] {w : ↥(closedForms n X)}
local notation "V(" j ")" => (Fin j → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin d)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv d)
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w)
    (hc : IsCompleteMetric w)
    (hR : ∀ (e : Chart n X) z, z ∈ e.val.target → ∀ v, 0 ≤ hw.ricci.val e z ![v, I • v])
    (Z : X → V(d))
    (hh : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (p : FunR) (hn : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hsub : ∀ (e : Chart n X) z, z ∈ e.val.target →
      Function.Surjective (fderiv ℂ (Z ∘ e.val.symm) z))
    (hP : ∀ (e : Chart n X) z, z ∈ e.val.target →
      let P := (metricMatrix w e z)⁻¹ * metricMatrix (ddC n X p) e z
      P ^ 2 = P) (x : X) :
    ∃ L : V(d) → X, L (Z x) = x ∧ (∀ t, Z (L t) = t) ∧
      ∀ (e : Chart n X) (t u v : E), L (S t) ∈ e.val.source →
        let f : E → ℝ := fun z ↦ p (L (S z))
        let J := fderiv ℝ ((e.val ∘ L) ∘ S) t
        fderiv ℝ (fderiv ℝ f) t u v =
          realMetricPairing (w.val e (e.val (L (S t)))) (T (J u)) (T (J v)) := by
  obtain ⟨L, -, -, hx, hZ, hr, hchart, -⟩ :=
    IsPositiveForm.exists_euclidean_horizontal_leaf.{0} hw hc hR Z hh p hn hsub hP x
  refine ⟨L, hx, hZ, ?_⟩
  intro e t u v ht f J
  have hf (z : E) : 2 * f z = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hr (S z)
  have h := hchart e (S t) ht
  have hd := h.1.differentiableAt (by simp)
  have hJ (b : E) : J b = fderiv ℂ (e.val ∘ L) (S t) (S b) := by
    dsimp only [J]
    rw [(euclideanModelEquiv d).symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      hd.fderiv_restrictScalars ℝ]
    rfl
  rw [fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq hf, hJ u, hJ v]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (h.2.2.2 (S u) (S v)).symm

example (x v : E) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ γ 0 = x ∧
      (∀ t, deriv γ t = v) ∧ (∀ t, deriv (deriv γ) t = 0) :=
  exists_contDiff_deriv_eq_const x v

example {Ω : Set ℝ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {γ : ℝ → E}
    (hγ : DifferentiableOn ℝ γ Ω) (hv : DifferentiableOn ℝ (deriv γ) Ω)
    (hzero : ∀ t ∈ Ω, deriv (deriv γ) t = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ω) :
    EqOn γ (fun t ↦ γ t₀ + (t - t₀) • deriv γ t₀) Ω :=
  eqOn_add_sub_smul_of_deriv_deriv_eq_zero ho hc hγ hv hzero ht₀

assert_no_sorry fderiv_fderiv_eq_inner_of_two_mul_eq_norm_sq
assert_no_sorry exists_contDiff_deriv_eq_const
assert_no_sorry eqOn_add_sub_smul_of_deriv_deriv_eq_zero
