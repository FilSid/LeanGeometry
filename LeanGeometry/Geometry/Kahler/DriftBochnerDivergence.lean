module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealPair
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-! # Divergence of the covariant acceleration

Work in a fixed Euclidean chart of a Kähler metric. Commuting the two
derivatives of a vector field produces the actual Ricci contraction of
the metric. The remaining connection commutator drops out of the trace.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)

/-- The covariant derivative of a vector field in real Euclidean coordinates. -/
@[expose] noncomputable def chartRealCovDeriv (w : ↥(closedForms n X)) (e : Chart n X)
    (W : E → E) (y : E) : EndR :=
  fderiv ℝ W y + chartRealConnection w e y (W y)

theorem chartRealCovDeriv_apply (w : ↥(closedForms n X)) (e : Chart n X)
    (W : E → E) (y p : E) :
    chartRealCovDeriv w e W y p = fderiv ℝ W y p + chartRealConnection w e y (W y) p := rfl

private theorem cov_deriv_differentiable (hw : IsPositiveForm w) (e : Chart n X)
    {W : E → E} {y : E} (hy : S y ∈ e.val.target) (hW : ContDiffAt ℝ 2 W y) :
    DifferentiableAt ℝ (chartRealCovDeriv w e W) y :=
  (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.add
    (((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).clm_apply
      (hW.differentiableAt (by norm_num)))

private theorem fderiv_cov_deriv (hw : IsPositiveForm w) (e : Chart n X)
    {W : E → E} {y : E} (hy : S y ∈ e.val.target) (hW : ContDiffAt ℝ 2 W y) (p v : E) :
    fderiv ℝ (chartRealCovDeriv w e W) y p v =
      fderiv ℝ (fderiv ℝ W) y p v + (chartRealConnection w e y v (fderiv ℝ W y p) +
        fderiv ℝ (chartRealConnection w e) y p v (W y)) := by
  let L := ContinuousLinearMap.apply ℝ E v
  let P := ContinuousLinearMap.apply ℝ EndR v
  have he : L ∘ chartRealCovDeriv w e W =ᶠ[𝓝 y] fun z ↦ fderiv ℝ W z v +
      chartRealConnection w e z v (W z) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact congrArg (_ + ·) (chartRealConnection_symm w e hz (W z) v)
  have hA := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have hd := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h := (L.hasFDerivAt.comp y hd).add
    ((P.hasFDerivAt.comp y hA).clm_apply (hW.differentiableAt (by norm_num)).hasFDerivAt)
  have hL := L.hasFDerivAt.comp y (cov_deriv_differentiable hw e hy hW).hasFDerivAt
  exact DFunLike.congr_fun (hL.unique (h.congr_of_eventuallyEq he)) p

private theorem cov_deriv_acceleration (hw : IsPositiveForm w) (e : Chart n X)
    {W : E → E} {y : E} (hy : S y ∈ e.val.target) (hW : ContDiffAt ℝ 2 W y) (p : E) :
    let H := chartRealCovDeriv w e W
    let A := chartRealConnection w e y (W y)
    chartRealCovDeriv w e (fun z ↦ H z (W z)) y p =
      H y (H y p) + chartRealCurvature w e y p (W y) (W y) +
        fderiv ℝ H y (W y) p + A (H y p) - H y (A p) := by
  intro H A
  have hd := cov_deriv_differentiable hw e hy hW
  rw [chartRealCovDeriv_apply, fderiv_clm_apply hd (hW.differentiableAt (by norm_num)),
    _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  unfold H A
  rw [fderiv_cov_deriv hw e hy hW, fderiv_cov_deriv hw e hy hW, chartRealCurvature_apply,
    (hW.isSymmSndFDerivAt (by norm_num)).eq p (W y),
    chartRealConnection_symm w e hy (chartRealCovDeriv w e W y (W y)) p,
    chartRealConnection_symm w e hy p (W y)]
  simp only [chartRealCovDeriv_apply, map_add]
  abel

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- The divergence of ∇_W W equals the trace of the square of ∇W, the
Ricci term and the derivative of the divergence in the direction W. -/
theorem IsPositiveForm.chartRealCovDeriv_trace_acceleration (hw : IsPositiveForm w)
    (e : Chart n X) {W : E → E} {y : E} (hy : S y ∈ e.val.target) (hW : ContDiffAt ℝ 2 W y) :
    let H := chartRealCovDeriv w e W
    LinearMap.trace ℝ E (chartRealCovDeriv w e (fun z ↦ H z (W z)) y).toLinearMap =
      LinearMap.trace ℝ E ((H y).toLinearMap * (H y).toLinearMap) +
        chartRealMetric hw.ricci e y (W y) (W y) +
        fderiv ℝ (fun z ↦ LinearMap.trace ℝ E (H z).toLinearMap) y (W y) := by
  intro H
  let A := (chartRealConnection w e y (W y)).toLinearMap
  let B := (H y).toLinearMap
  let R := chartRealCurvature w e y
  have h : (chartRealCovDeriv w e (fun z ↦ H z (W z)) y).toLinearMap =
      B * B + ((R.flip (W y)).flip (W y)).toLinearMap +
        (fderiv ℝ H y (W y)).toLinearMap + A * B - B * A :=
    LinearMap.ext fun p ↦ cov_deriv_acceleration hw e hy hW p
  let r : (E →ₗ[ℝ] E) ≃ₗ[ℝ] EndR := LinearMap.toContinuousLinearMap
  let tr := ((LinearMap.trace ℝ E).comp r.symm.toLinearMap).toContinuousLinearMap
  have htr := tr.hasFDerivAt.comp y (cov_deriv_differentiable hw e hy hW).hasFDerivAt
  rw [h, map_sub, map_add, LinearMap.trace_mul_comm ℝ A B, add_sub_cancel_right, map_add,
    map_add, hw.chartRealCurvature_ricci e hy]
  exact congrArg (_ + ·) (DFunLike.congr_fun htr.fderiv.symm (W y))

end LeanGeometry.Kahler
