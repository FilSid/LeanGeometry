module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardHolomorphic
public import LeanGeometry.Geometry.Kahler.HorizontalBackwardVertical
import LeanGeometry.Geometry.Kahler.LoweredCurvature
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # The antiholomorphic derivative at a critical point

In a holomorphic chart the covariant derivative of a holomorphic vector
field is its complex Jacobian plus a connection term. At a zero of the
field that correction has complex-linear differential as well. This
gives the vanishing at the limit point used in backward transport.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem correction_rotate {A : V → E →L[ℝ] E} {Z : V → V} {z : V}
    (hA : DifferentiableAt ℝ A z) (hi : ∀ u, A z (I • u) = I • A z u)
    (hZ : DifferentiableAt ℂ Z z) (h₀ : Z z = 0) (v : V) :
    let B := fun y ↦ S (A y (T (Z y)))
    DifferentiableAt ℝ B z ∧ fderiv ℝ B z (I • v) = I • fderiv ℝ B z v := by
  intro B
  have hT : DifferentiableAt ℝ ((T) ∘ Z) z := (T).differentiableAt.comp z (hZ.restrictScalars ℝ)
  have hB : B = S ∘ (fun y ↦ A y (((T) ∘ Z) y)) := rfl
  rw [hB]
  refine ⟨(S).differentiableAt.comp z (hA.clm_apply hT), ?_⟩
  rw [ContinuousLinearEquiv.comp_fderiv, fderiv_clm_apply hA hT,
    ContinuousLinearEquiv.comp_fderiv, hZ.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.comp_apply,
    Function.comp_apply, h₀, map_zero, add_zero]
  change S (A z (T (fderiv ℂ Z z (I • v)))) = I • S (A z (T (fderiv ℂ Z z v)))
  rw [map_smul, show T (I • fderiv ℂ Z z v) = I • T (fderiv ℂ Z z v) from rfl, hi]
  rfl

omit [IsManifold 𝓘(ℂ, V) ω X] in
/-- Raising an index of a smooth form gives a smooth endomorphism. -/
theorem IsPositiveForm.contDiffAt_inverse_mul_metricMatrix (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target) :
    ContDiffAt ℝ ∞ (fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y) z := by
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ ↦ (hw.contDiffAt_inverse_metric_entry e hz i k).mul
    (metricMatrix_entry_smooth b e hz k j)

/-- A holomorphic gradient with the indicated Hessian has vanishing
antiholomorphic Hessian derivative at each of its zeros. -/
theorem IsPositiveForm.wirtingerBar_projection_eq_zero_of_gradientSq_zero (hw : IsPositiveForm w)
    (p : FunR) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (h₀ : hw.gradientSq p (e.val.symm z) = 0)
    (ha : ∀ x ∈ e.val.target, ContDiffAt ℂ ω (hw.chartGradient p e) x)
    (hH : ∀ y : E, S y ∈ e.val.target → ∀ u,
      chartRealCovDeriv w e (hw.chartRealGradient p e) y u =
        T (((metricMatrix w e (S y))⁻¹ * metricMatrix (ddC n X p) e (S y)) *ᵥ S u))
    (v : V) :
    wirtingerBar (fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x) z v = 0 := by
  let Z := hw.chartGradient p e
  let P := fun x ↦ (metricMatrix w e x)⁻¹ * metricMatrix (ddC n X p) e x
  have hZ : Z z = 0 := by
    rw [hw.gradientSq_apply p e hz] at h₀
    exact Classical.byContradiction fun hn ↦ (hw e z hz (Z z) hn).ne' h₀
  have hT : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hP : DifferentiableAt ℝ P z :=
    (hw.contDiffAt_inverse_mul_metricMatrix (ddC n X p) e hz).differentiableAt (by simp)
  ext i j
  let u : V := Pi.single j 1
  let A := fun y ↦ chartRealConnection w e (T y) (T u)
  let B := fun y ↦ S (A y (T (Z y)))
  let D := fun y ↦ fderiv ℂ Z y u
  have hA : DifferentiableAt ℝ A z :=
    (((hw.chartRealConnection_smooth e hT).differentiableAt (by simp)).comp z
      (T).differentiableAt).clm_apply (differentiableAt_const _)
  have hD : DifferentiableAt ℂ D z :=
    ((ha z hz).fderiv_right (m := 1) (by simp)).differentiableAt_one.clm_apply
      (differentiableAt_const _)
  obtain ⟨hB,hi⟩ := correction_rotate (Z := Z) hA
    (hw.chartRealConnection_rotate e hT (T u)) ((ha z hz).differentiableAt (by simp)) hZ v
  have he : (fun x ↦ P x i j) =ᶠ[𝓝 z] (ContinuousLinearMap.proj i : V →L[ℂ] ℂ) ∘ (D + B) := by
    filter_upwards [e.val.open_target.eventually_mem hz] with x hx
    have ht : S (T x) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
    have h := hH (T x) ht (T u)
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e ht] at h
    unfold IsPositiveForm.chartRealGradient at h
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
      ((ha x hx).differentiableAt (by simp)).fderiv_restrictScalars ℝ] at h
    have hcol : P x *ᵥ u = D x + B x := by
      apply (T).injective
      rw [map_add, show B x = S (A x (T (Z x))) from rfl, ContinuousLinearEquiv.apply_symm_apply]
      exact h.symm
    have hh := congrFun hcol i
    change P x i j = (D x + B x) i
    simpa only [u, mulVec_single_one, Matrix.col_apply] using hh
  rw [← wirtingerBar_apply hP, wirtingerBar_congr he,
    wirtingerBar_comp_clm _ ((hD.restrictScalars ℝ).add hB)]
  have hbar : wirtingerBar (D + B) z v = 0 := by
    rw [wirtingerBar, fderiv_add (hD.restrictScalars ℝ) hB, hD.fderiv_restrictScalars ℝ]
    change (2 : ℂ)⁻¹ • ((fderiv ℂ D z v + fderiv ℝ B z v) +
      I • (fderiv ℂ D z (I • v) + fderiv ℝ B z (I • v))) = _
    rw [show fderiv ℝ B z (I • v) = _ from hi, map_smul, ← smul_add, smul_smul, I_mul_I,
      neg_one_smul, add_neg_cancel, smul_zero]
  rw [hbar, map_zero]
  rfl

end LeanGeometry.Kahler
