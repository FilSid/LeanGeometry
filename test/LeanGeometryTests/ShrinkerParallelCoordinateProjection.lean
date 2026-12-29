module

import LeanGeometry.Geometry.Kahler.ParallelCoordinateProjection
import Mathlib.Util.AssertNoSorry

open LeanGeometry.Kahler KAWA Complex Matrix Filter
open scoped Topology Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "V(" j ")" => (Fin j → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {W : E → E} (hW : ContDiffAt ℝ 2 W y)
    (hpar : ∀ᶠ x in 𝓝 y, ∀ v, chartRealCovDeriv w e W x v = 0)
    (u v : E) : chartRealCurvature w e y u v (W y) = 0 :=
  hw.chartRealCurvature_eq_zero_of_parallel e hy hW hpar u v

example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {ι : Type*} [Fintype ι] (W : ι → E → E) (P : E → E → E)
    (hW : ∀ i, ContDiffAt ℝ 2 (W i) y)
    (hpar : ∀ i, ∀ᶠ x in 𝓝 y, ∀ v, chartRealCovDeriv w e (W i) x v = 0)
    (hP : ∀ᶠ x in 𝓝 y, ∀ p, P x p = ∑ i, chartRealMetric w e x (W i x) p • W i x)
    (u v b : E) :
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0 :=
  hw.parallel_of_frame e hy W P hW hpar hP u v b

variable [IsManifold 𝓘(ℂ, V(n)) ω X]
local notation "FunR" => C^∞⟮𝓘(ℝ, V(n)), X; ℝ⟯

example (hw : IsPositiveForm w) (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (v : E) :
    let W := fun i ↦ hw.chartRealGradient (Sum.elim s r i) e y
    T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v) =
      ∑ i, chartRealMetric w e y (W i) v • W i :=
  hw.raised_eq_sum_of_coordinates p s r Z hnorm hZ hhol e hy v

example (hw : IsPositiveForm w) (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (hpar : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (s i) e) y v = 0)
    (hrot : ∀ i (e : Chart n X) y, S y ∈ e.val.target → ∀ v,
      chartRealCovDeriv w e (hw.chartRealGradient (r i) e) y v = 0)
    (e : Chart n X) (y : E) (hy : S y ∈ e.val.target) (u v b : E) :
    let P := fun x (t : E) ↦
      T (((metricMatrix w e (S x))⁻¹ * metricMatrix (ddC n X p) e (S x)) *ᵥ S t)
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0 :=
  hw.parallel_projection_of_coordinates p s r Z hnorm hZ hhol hpar hrot e y hy u v b

-- Xu–Zhang expand the projected vector itself in the gradient frame.
example (hw : IsPositiveForm w) (p : FunR) (s r : Fin d → FunR) (Z : X → V(d))
    (hnorm : ∀ x, 2 * p x = ∑ i, ‖Z x i‖ ^ 2)
    (hZ : ∀ x i, Z x i = (s i x : ℂ) + I * (r i x : ℂ))
    (hhol : ∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (hP : let A := (metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)
          A ^ 2 = A) (v : E) :
    let W := fun i ↦ hw.chartRealGradient (Sum.elim s r i) e y
    let Pv := T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S v)
    Pv = ∑ i, chartRealMetric w e y Pv (W i) • W i := by
  intro W Pv
  have h := hw.raised_eq_sum_of_coordinates p s r Z hnorm hZ hhol e hy Pv
  dsimp only at h hP
  conv_lhs at h => unfold Pv
  rw [ContinuousLinearEquiv.symm_apply_apply, mulVec_mulVec, ← pow_two, hP] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [chartRealMetric_symm w e hy]

-- The frame may be empty.
example (hw : IsPositiveForm w) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    (P : E → E → E) (hP : ∀ᶠ x in 𝓝 y, ∀ v, P x v = 0) (u v b : E) :
    chartRealCovDeriv w e (fun x ↦ P x v) y u = P y (chartRealConnection w e y u v) ∧
      chartRealCurvature w e y u v (P y b) = 0 :=
  hw.parallel_of_frame e hy (fun _ : Fin 0 ↦ 0) P (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
    (hP.mono fun x hx v ↦ by rw [hx, Finset.univ_eq_empty, Finset.sum_empty]) u v b

assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.chartRealCurvature_eq_zero_of_parallel
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.parallel_of_frame
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.raised_eq_sum_of_coordinates
assert_no_sorry LeanGeometry.Kahler.IsPositiveForm.parallel_projection_of_coordinates
