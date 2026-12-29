module

public import LeanGeometry.Geometry.Kahler.HorizontalParallel
import LeanGeometry.Bridges.Kahler.HorizontalParallelRadial
import LeanGeometry.Geometry.Kahler.HorizontalBackwardZero
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Parallel horizontal sections on a common chart neighborhood

Apply the radial transport construction to the actual raised endomorphism
in the real chart. The hypotheses concern the antiholomorphic derivative
and the curvature on the image, so every horizontal initial value has a
smooth parallel extension on the same connected open neighborhood.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

private noncomputable def matrix_action :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] E →L[ℝ] E where
  toFun D := LinearMap.toContinuousLinearMap
    ((T).toLinearEquiv.conj (D.mulVecLin.restrictScalars ℝ))
  map_add' D B := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change T ((D + B) *ᵥ S v) = T (D *ᵥ S v) + T (B *ᵥ S v)
    rw [add_mulVec, map_add]
  map_smul' r D := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change T ((r • D) *ᵥ S v) = r • T (D *ᵥ S v)
    rw [smul_mulVec, map_smul]

/-- A horizontal vector extends to a smooth parallel field on a ball chosen
independently of that vector. -/
theorem IsPositiveForm.exists_local_parallel_of_wirtingerBar_eq_zero
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    (hbar : ∀ z ∈ e.val.target, ∀ v,
      wirtingerBar (fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z) z v = 0)
    (hR : ∀ x, S x ∈ e.val.target → ∀ u v p,
      chartRealCurvature w e x u v
        (T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)) = 0)
    {y : E} (hy : S y ∈ e.val.target) :
    let P := fun x (p : E) ↦ T (((metricMatrix w e (S x))⁻¹ * metricMatrix b e (S x)) *ᵥ S p)
    ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ y ∈ U ∧ (∀ z ∈ U, S z ∈ e.val.target) ∧
      ∀ p, P y p = p → ∃ W : E → E, W y = p ∧ ContDiffOn ℝ ∞ W U ∧
        ∀ x ∈ U, P x (W x) = W x ∧ ∀ v, chartRealCovDeriv w e W x v = 0 := by
  intro P
  let A := chartRealConnection w e
  let Z := (S) ⁻¹' e.val.target
  have ho : IsOpen Z := e.val.open_target.preimage (S).continuous
  let B := fun z ↦ (metricMatrix w e z)⁻¹ * metricMatrix b e z
  let Q := fun x ↦ matrix_action (n := n) (B (S x))
  have hQ (x : E) (hx : x ∈ Z) : DifferentiableAt ℝ Q x ∧
      ∀ u v, fderiv ℝ Q x u v + A x u (Q x v) = Q x (A x u v) := by
    have hb : DifferentiableAt ℝ B (S x) :=
      (hw.contDiffAt_inverse_mul_metricMatrix b e hx).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ Q x :=
      (matrix_action (n := n)).toContinuousLinearMap.differentiableAt.comp x
        (hb.comp x (S).differentiableAt)
    refine ⟨hd, fun u v ↦ ?_⟩
    have hk := hw.chartRealCovDeriv_raised_of_wirtingerBar_eq_zero b e hx (hbar _ hx) u v
    change chartRealCovDeriv w e (fun z ↦ Q z v) x u = Q x (A x u v) at hk
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e hx, fderiv_clm_apply hd
      (differentiableAt_const v)] at hk
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fderiv_const_apply, _root_.zero_apply, map_zero, zero_add] at hk
    exact hk
  have hr (x) (hx : x ∈ Z) (p : E) (hp : Q x p = p) (u v : E) :
      fderiv ℝ A x u v p + A x u (A x v p) - (fderiv ℝ A x v u p + A x v (A x u p)) = 0 := by
    have hh : chartRealCurvature w e x u v (Q x p) = 0 := hR x hx u v p
    rw [hp] at hh
    exact hh
  obtain ⟨U, hu, hc, hn, ht, he⟩ := exists_local_parallel_of_curvature_zero A Q ho
    (fun _ hz ↦ hw.chartRealConnection_smooth e hz) hQ hr hy
  refine ⟨U, hu, hc, hn, fun _ hz ↦ ht hz, fun p hp ↦ ?_⟩
  obtain ⟨W, hi, hs, hW⟩ := he p hp
  refine ⟨W, hi, hs, fun x hx ↦ ⟨(hW x hx).1, fun v ↦ ?_⟩⟩
  rw [chartRealCovDeriv_apply, chartRealConnection_symm w e (ht hx)]
  exact (hW x hx).2 v

end LeanGeometry.Kahler
