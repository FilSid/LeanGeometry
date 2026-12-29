module

import LeanGeometry.Geometry.Kahler.ParallelCoordinateProjection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Matrix Filter
open scoped Topology Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "C" => (Fin d → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, Fin n → ℂ), X; ℝ⟯

-- Pull a local gradient decomposition back to the given smooth P.
-- Test the actual tensor identity on a nonconstant vector field in any direction.
example (hw : IsPositiveForm w) (e : Chart n X) (y : E) (hy : S y ∈ e.val.target)
    (Z : X → C) (p : FunR) (a b : Fin d → FunR)
    (hhol : ∀ (c : Chart n X) z, z ∈ c.val.target → ContDiffAt ℂ ω (Z ∘ c.val.symm) z)
    (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hz : ∀ x i, Z x i = (a i x : ℂ) + I * (b i x : ℂ))
    (P : E → E →L[ℝ] E) (hd : DifferentiableAt ℝ P y)
    (hmatch : ∀ᶠ x in 𝓝 y, ∀ v, P x v =
      T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S v))
    (hpar : ∀ i, ∀ᶠ x in 𝓝 y, ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (Sum.elim a b i) e) x v = 0)
    (U : E → E) (hu : DifferentiableAt ℝ U y) (t k : E) :
    chartRealCovDeriv w e (fun x ↦ P x (U x)) y t = P y (chartRealCovDeriv w e U y t) ∧
      chartRealCurvature w e y t (U y) (P y k) = 0 := by
  let W := fun i ↦ hw.chartRealGradient (Sum.elim a b i) e
  have he : ∀ᶠ x in 𝓝 y, ∀ v, P x v = ∑ i, chartRealMetric w e x (W i x) v • W i x := by
    filter_upwards [hmatch, (S).continuous.continuousAt.eventually
      (e.val.open_target.eventually_mem hy)] with x hm hx v
    exact (hm v).trans (hw.raised_eq_sum_of_coordinates p a b Z hp hz hhol e hx v)
  obtain ⟨h, hr⟩ := hw.parallel_of_frame e hy W (fun z ↦ P z)
    (fun i ↦ (hw.chartRealGradient_smooth _ e hy).of_le (by simp)) hpar he t (U y) k
  refine ⟨?_, hr⟩
  rw [chartRealCovDeriv_apply, fderiv_clm_apply hd (differentiableAt_const (U y))] at h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, _root_.zero_apply, map_zero, zero_add] at h
  rw [chartRealCovDeriv_apply, fderiv_clm_apply hd hu, _root_.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, add_assoc, h,
    chartRealCovDeriv_apply, chartRealConnection_symm w e hy (U y) t, map_add]

-- In the coordinate version test curvature on a horizontal vector fixed by P.
example (hw : IsPositiveForm w) (e : Chart n X) (y : E) (hy : S y ∈ e.val.target)
    (Z : X → C) (p : FunR) (a b : Fin d → FunR)
    (hhol : ∀ (c : Chart n X) z, z ∈ c.val.target → ContDiffAt ℂ ω (Z ∘ c.val.symm) z)
    (hp : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hz : ∀ x i, Z x i = (a i x : ℂ) + I * (b i x : ℂ))
    (hpar : ∀ i (c : Chart n X) z, S z ∈ c.val.target → ∀ v,
      chartRealCovDeriv w c (hw.chartRealGradient (Sum.elim a b i) c) z v = 0)
    (u v z : E)
    (hfix : T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S z) = z) :
    chartRealCurvature w e y u v z = 0 := by
  have h := (hw.parallel_projection_of_coordinates p a b Z hp hz hhol
    (fun i ↦ hpar (.inl i)) (fun i ↦ hpar (.inr i)) e y hy u v z).2
  exact hfix ▸ h

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_eq_zero_of_parallel
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.parallel_of_frame
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raised_eq_sum_of_coordinates
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.parallel_projection_of_coordinates
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_eq_zero_of_parallel
#print axioms LeanGeometry.Kahler.IsPositiveForm.parallel_of_frame
#print axioms LeanGeometry.Kahler.IsPositiveForm.raised_eq_sum_of_coordinates
#print axioms LeanGeometry.Kahler.IsPositiveForm.parallel_projection_of_coordinates
