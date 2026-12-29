module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # The real curvature in a Kähler chart

The curvature is the alternating derivative of the real connection plus
the commutator of its coefficients. The complex structure commutes with
this curvature. The trace of the rotated curvature is determined by the
logarithmic volume density because its commutator term has zero trace.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex ContinuousLinearMap Filter
open scoped Topology ContDiff Manifold

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)
local notation "Symb" => (E →L[ℝ] EndR)

/-- The curvature convention R(u,v)p = ∇ᵤ∇ᵥp − ∇ᵥ∇ᵤp in constant coordinates. -/
@[expose] def chartRealCurvature (w : ↥(closedForms n X)) (e : Chart n X) (y : E) :
    E →L[ℝ] E →L[ℝ] EndR :=
  let : NormedAddCommGroup EndR := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ EndR := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup Symb := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ Symb := ContinuousLinearMap.toNormedSpace
  let A := chartRealConnection w e y
  let D := fderiv ℝ (chartRealConnection w e) y
  let H : E →L[ℝ] Symb := D + (compL ℝ E E E).bilinearComp A A
  H - H.flip

theorem chartRealCurvature_apply (w : ↥(closedForms n X)) (e : Chart n X) (y u v p : E) :
    let A := chartRealConnection w e y
    let D := fderiv ℝ (chartRealConnection w e) y
    chartRealCurvature w e y u v p =
      D u v p + A u (A v p) - (D v u p + A v (A u p)) := rfl

private theorem derivative_symm (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    let D := fderiv ℝ (chartRealConnection w e) y
    D u v p = D u p v := by
  let P := (flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap
  have he : chartRealConnection w e =ᶠ[𝓝 y] P ∘ chartRealConnection w e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext
      (chartRealConnection_symm w e hz a)
  have hd := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have h := hd.unique ((P.hasFDerivAt.comp y hd).congr_of_eventuallyEq he)
  exact congrArg (fun D : E →L[ℝ] Symb ↦ D u v p) h

private theorem derivative_rotate (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    let D := fderiv ℝ (chartRealConnection w e) y
    D u v (I • p) = I • D u v p := by
  let L (p : E) := (ContinuousLinearMap.apply ℝ E p).comp
    (ContinuousLinearMap.apply ℝ EndR v)
  have he : L (I • p) ∘ chartRealConnection w e =ᶠ[𝓝 y]
      I • (L p ∘ chartRealConnection w e) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact hw.chartRealConnection_rotate e hz v p
  have hd := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have h := ((L (I • p)).hasFDerivAt.comp y hd).unique
    ((((L p).hasFDerivAt.comp y hd).const_smul I).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h u

theorem IsPositiveForm.chartRealCurvature_rotate (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartRealCurvature w e y u v (I • p) = I • chartRealCurvature w e y u v p := by
  simp only [chartRealCurvature_apply, derivative_rotate hw e hy,
    hw.chartRealConnection_rotate e hy, smul_add, smul_sub]

/-- The first Bianchi identity, using only symmetry of the chart coefficients. -/
theorem IsPositiveForm.chartRealCurvature_bianchi (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartRealCurvature w e y u v p =
      chartRealCurvature w e y p v u - chartRealCurvature w e y p u v := by
  simp only [chartRealCurvature_apply]
  rw [derivative_symm hw e hy u v p, derivative_symm hw e hy v u p,
    derivative_symm hw e hy p v u, chartRealConnection_symm w e hy v p,
    chartRealConnection_symm w e hy u p, chartRealConnection_symm w e hy v u]
  abel

private theorem trace_derivative (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    LinearMap.trace ℝ E (fderiv ℝ (chartRealConnection w e) y u v).toLinearMap =
      fderiv ℝ (fderiv ℝ (fun z ↦ Real.log (metricMatrix w e z).det.re)) (S y) (S u) (S v) := by
  let r : (E →ₗ[ℝ] E) ≃ₗ[ℝ] EndR := LinearMap.toContinuousLinearMap
  let tr : EndR →ₗ[ℝ] ℝ := (LinearMap.trace ℝ E).comp r.symm.toLinearMap
  let L := tr.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ EndR v)
  let H := ContinuousLinearMap.apply ℝ ℝ (S v)
  let F := fun z ↦ Real.log (metricMatrix w e z).det.re
  have hF : ContDiffAt ℝ ∞ F (S y) :=
    (reCLM.contDiff.contDiffAt.comp _ (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne'
  have hd := ((hw.chartRealConnection_smooth e hy).differentiableAt (by simp)).hasFDerivAt
  have hf := (hF.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have he : L ∘ chartRealConnection w e =ᶠ[𝓝 y] H ∘ (fderiv ℝ F ∘ S) := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact hw.chartRealConnection_trace e hz v
  have h := (L.hasFDerivAt.comp y hd).unique
    ((H.hasFDerivAt.comp y (hf.comp y (S).hasFDerivAt)).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h u

/-- The trace of the real curvature vanishes. Both the commutator
and the antisymmetrized second derivative have zero trace. -/
theorem IsPositiveForm.chartRealCurvature_trace_zero (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    LinearMap.trace ℝ E (chartRealCurvature w e y u v).toLinearMap = 0 := by
  let A := chartRealConnection w e y
  let D := fderiv ℝ (chartRealConnection w e) y
  have he : (chartRealCurvature w e y u v).toLinearMap =
      (D u v).toLinearMap + (A u).toLinearMap * (A v).toLinearMap -
        ((D v u).toLinearMap + (A v).toLinearMap * (A u).toLinearMap) := by
    exact LinearMap.ext fun p ↦ chartRealCurvature_apply w e y u v p
  let F := fun z ↦ Real.log (metricMatrix w e z).det.re
  have hf : ContDiffAt ℝ 2 F (S y) :=
    ((reCLM.contDiff.contDiffAt.comp _ (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne').of_le (by simp)
  rw [he, map_sub, map_add, map_add, LinearMap.trace_mul_comm, add_sub_add_right_eq_sub,
    trace_derivative hw e hy, trace_derivative hw e hy]
  exact sub_eq_zero.mpr ((hf.isSymmSndFDerivAt (by simp)).eq (S u) (S v))

variable [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X]

/-- Real trace of J composed with R(u,v), with KAWA's normalization of dᶜ. -/
theorem IsPositiveForm.chartRealCurvature_trace (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    LinearMap.trace ℝ E (I • chartRealCurvature w e y u v).toLinearMap =
      2 * hw.ricci.val e (S y) ![S u,S v] := by
  let A := chartRealConnection w e y
  let D := fderiv ℝ (chartRealConnection w e) y
  have hA (u p : E) : A (I • u) p = I • A u p := by
    unfold A
    rw [chartRealConnection_symm w e hy, hw.chartRealConnection_rotate e hy,
      chartRealConnection_symm w e hy]
  have hD (u v p : E) : D u (I • v) p = I • D u v p := by
    unfold D
    rw [derivative_symm hw e hy, derivative_rotate hw e hy, derivative_symm hw e hy]
  have he : (I • chartRealCurvature w e y u v).toLinearMap =
      (D u (I • v)).toLinearMap + (A (I • u)).toLinearMap * (A v).toLinearMap -
        ((D v (I • u)).toLinearMap + (A v).toLinearMap * (A (I • u)).toLinearMap) := by
    refine LinearMap.ext fun p ↦ ?_
    change I • chartRealCurvature w e y u v p =
      D u (I • v) p + A (I • u) (A v p) - (D v (I • u) p + A v (A (I • u) p))
    rw [chartRealCurvature_apply, smul_sub, smul_add, smul_add, hD, hD, hA, hA]
    rw [show A v (I • A u p) = I • A v (A u p) from hw.chartRealConnection_rotate e hy _ _]
  rw [he, map_sub, map_add, map_add, LinearMap.trace_mul_comm, add_sub_add_right_eq_sub,
    trace_derivative hw e hy, trace_derivative hw e hy]
  let F := fun z ↦ Real.log (metricMatrix w e z).det.re
  have hf : ContDiffAt ℝ 2 F (S y) :=
    ((reCLM.contDiff.contDiffAt.comp _ (metricMatrix_det_contDiffAt w e hy)).log
      (hw.det_pos e hy).ne').of_le (by simp)
  rw [hw.ricci_apply e hy, ContinuousAlternatingMap.neg_apply, localDDC,
    extDeriv_dC_eq hf]
  have hs := (hf.isSymmSndFDerivAt (by simp)).eq (S v) (I • S u)
  change fderiv ℝ (fderiv ℝ F) (S y) (S u) (I • S v) -
    fderiv ℝ (fderiv ℝ F) (S y) (S v) (I • S u) =
    2 * -(2 * (leviValue (fderiv ℝ (fderiv ℝ F) (S y)) (S u) (S v)).im)
  simp only [leviValue]
  linarith only [hs]

end
end LeanGeometry.Kahler
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Trace comparison in any chart in which the real curvature satisfies
the pair symmetry. -/
theorem IsPositiveForm.chartRealCurvature_contraction (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (hpair : ∀ a b p q : E,
      chartRealMetric w e y (chartRealCurvature w e y a b p) q =
        chartRealMetric w e y (chartRealCurvature w e y p q a) b)
    (u v : E) :
    let R := chartRealCurvature w e y
    LinearMap.trace ℝ E ((R.flip v).flip u).toLinearMap +
        LinearMap.trace ℝ E ((R.flip u).flip v).toLinearMap =
      2 * chartRealMetric hw.ricci e y u v := by
  intro R
  let J := (I • ContinuousLinearMap.id ℝ E).toLinearMap
  let P := ((R.flip (I • v)).flip u).toLinearMap
  have hp : P * J = ((R.flip v).flip u).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    change chartRealCurvature w e y (I • p) (I • v) u = chartRealCurvature w e y p v u
    apply (hw.chartRealMetric_invertible e hy).injective
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rw [hpair, hpair p v, hw.chartRealCurvature_rotate e hy, chartRealMetric_rotate w e hy]
  have h : (I • R u (I • v)).toLinearMap = J * P + ((R.flip u).flip v).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    change I • R u (I • v) p = I • R p (I • v) u + R p u v
    unfold R
    rw [hw.chartRealCurvature_bianchi e hy, hw.chartRealCurvature_rotate e hy, smul_sub,
      smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add]
  have ht := hw.chartRealCurvature_trace e hy u (I • v)
  rw [h, map_add, LinearMap.trace_mul_comm, hp] at ht
  rw [chartRealMetric, realMetricPairing_apply]
  exact ht

end LeanGeometry.Kahler
