module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
public import LeanGeometry.Geometry.Kahler.VolumeVariation
public import LeanGeometry.Geometry.Kahler.TraceDivergence
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! # Real connection coefficients in a Kähler chart

Raise the last slot of the Koszul bracket with the metric. This constructs
a smooth bilinear map on the chart target, without choosing a real frame.
-/

public section
namespace LeanGeometry.Kahler

open KAWA ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "Cov" => (E →L[ℝ] ℝ)
local notation "Bilin" => (E →L[ℝ] Cov)
local notation "Symb" => (E →L[ℝ] E →L[ℝ] E)

theorem IsPositiveForm.chartRealMetric_invertible (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) : (chartRealMetric w e y).IsInvertible := by
  let G := chartRealMetric w e y
  have hi : Function.Injective G.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hh : G v v = 0 := DFunLike.congr_fun hv v
    rw [show G = chartRealMetric w e y from rfl, chartRealMetric, realMetricPairing_apply] at hh
    exact (hw e _ hy (S v) ((S).map_ne_zero_iff.mpr hn)).ne' hh
  have hr : Module.finrank ℝ E = Module.finrank ℝ Cov := by
    let r : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cov := LinearMap.toContinuousLinearMap
    rw [← r.finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨(LinearEquiv.ofBijective G.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- The real Levi–Civita coefficients as a bilinear map in the Euclidean chart. -/
@[expose] def chartRealConnection (w : ↥(closedForms n X)) (e : Chart n X) (y : E) : Symb :=
  let D := fderiv ℝ (chartRealMetric w e) y
  let P := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let K := P.comp D + (P.comp D).flip - P.comp D.flip
  (1 / 2 : ℝ) • (compL ℝ E Cov E (chartRealMetric w e y).inverse).comp K

theorem chartRealConnection_apply (w : ↥(closedForms n X)) (e : Chart n X) (y u v : E) :
    chartRealConnection w e y u v =
      (1 / 2 : ℝ) • (chartRealMetric w e y).inverse (chartKoszul w e y u v) := rfl

theorem IsPositiveForm.chartRealConnection_smooth (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) : ContDiffAt ℝ ∞ (chartRealConnection w e) y := by
  let : NormedAddCommGroup Bilin := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ Bilin := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] Bilin) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] Bilin) := ContinuousLinearMap.toNormedSpace
  have hg := chartRealMetric_smooth w e hy
  have hd := hg.fderiv_right (m := ∞) (by simp)
  let P := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hp : ContDiffAt ℝ ∞ (fun z ↦ P.comp (fderiv ℝ (chartRealMetric w e) z)) y :=
    contDiffAt_const.clm_comp hd
  have hl : ContDiff ℝ ∞ (flipₗᵢ ℝ E E Cov) :=
    LinearIsometryEquiv.contDiff (𝕜 := ℝ) («E» := E →L[ℝ] Bilin) (F := E →L[ℝ] Bilin) _
  have hk := (hp.add (hl.contDiffAt.comp y hp)).sub (contDiffAt_const (c := P) |>.clm_comp (hl.contDiffAt.comp y hd))
  have hi := (hw.chartRealMetric_invertible e hy).contDiffAt_map_inverse.comp y hg
  exact (((compL ℝ E Cov E).contDiff.contDiffAt.comp y hi).clm_comp hk).const_smul
    (1 / 2 : ℝ)

theorem IsPositiveForm.chartRealConnection_lower (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartRealMetric w e y (chartRealConnection w e y u v) p =
      1 / 2 * chartKoszul w e y u v p := by
  rw [chartRealConnection_apply, map_smul, (hw.chartRealMetric_invertible e hy).self_apply_inverse]
  rfl

theorem fderiv_chartRealMetric_symm (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p u v : E) :
    fderiv ℝ (chartRealMetric w e) y p u v = fderiv ℝ (chartRealMetric w e) y p v u := by
  let P := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : chartRealMetric w e =ᶠ[𝓝 y] P ∘ chartRealMetric w e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext (chartRealMetric_symm w e hz a)
  have hd := ((chartRealMetric_smooth w e hy).differentiableAt (by simp)).hasFDerivAt
  have h := hd.unique ((P.hasFDerivAt.comp y hd).congr_of_eventuallyEq he)
  exact congrArg (fun D : E →L[ℝ] Bilin ↦ D p u v) h

theorem chartRealConnection_symm (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    chartRealConnection w e y u v = chartRealConnection w e y v u := by
  have h : chartKoszul w e y u v = chartKoszul w e y v u := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rw [chartKoszul_apply, chartKoszul_apply, fderiv_chartRealMetric_symm w e hy p u v, add_comm]
  rw [chartRealConnection_apply, chartRealConnection_apply, h]

/-- Metric compatibility for constant coordinate vectors. -/
theorem IsPositiveForm.chartRealConnection_metric (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    fderiv ℝ (chartRealMetric w e) y u v p =
      chartRealMetric w e y (chartRealConnection w e y u v) p +
      chartRealMetric w e y v (chartRealConnection w e y u p) := by
  rw [chartRealMetric_symm w e hy v, hw.chartRealConnection_lower e hy,
    hw.chartRealConnection_lower e hy, chartKoszul_apply, chartKoszul_apply,
    fderiv_chartRealMetric_symm w e hy u p v, fderiv_chartRealMetric_symm w e hy v p u,
    fderiv_chartRealMetric_symm w e hy p v u]
  linarith

end
end LeanGeometry.Kahler

/-! # Parallel complex structure

Using the exterior derivative on constant chart vectors, the real
connection of a closed (1,1)-form commutes with multiplication by i.
-/

namespace LeanGeometry.Kahler

open KAWA Complex Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

theorem chartRealMetric_rotate (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    chartRealMetric w e y (I • u) (I • v) = chartRealMetric w e y u v := by
  have hi (a b : V) : w.val e (S y) ![I • a,I • b] = w.val e (S y) ![a,b] := by
    rw [metricMatrix_eval w e hy, metricMatrix_eval w e hy, star_smul, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, star_def, conj_I, smul_smul, neg_mul, I_mul_I,
      neg_neg, one_smul]
  unfold chartRealMetric
  rw [realMetricPairing_apply, realMetricPairing_apply]
  exact hi (S u) (I • S v)

private theorem metric_derivative_rotate (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p u v : E) :
    fderiv ℝ (chartRealMetric w e) y p (I • u) (I • v) =
      fderiv ℝ (chartRealMetric w e) y p u v := by
  let L (u v : E) := (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
  have he : L (I • u) (I • v) ∘ chartRealMetric w e =ᶠ[𝓝 y] L u v ∘ chartRealMetric w e := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)]
      with z hz
    exact chartRealMetric_rotate w e hz u v
  have hd := ((chartRealMetric_smooth w e hy).differentiableAt (by simp)).hasFDerivAt
  have h := ((L (I • u) (I • v)).hasFDerivAt.comp y hd).unique
    (((L u v).hasFDerivAt.comp y hd).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h p

private theorem closed_real (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u p v : E) :
    let D := fderiv ℝ (chartRealMetric w e) y
    D u p (I • v) - D p u (I • v) + D v u (I • p) = 0 := by
  intro D
  have hD (u p v : E) : -D u p (I • v) =
      fderiv ℝ (w.val e) (S y) (S u) ![S p, S v] := by
    rw [← map_neg, show D = fderiv ℝ (chartRealMetric w e) y from rfl,
      fderiv_chartRealMetric w e hy, map_neg, show S (I • v) = I • S v from rfl,
      smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have h := DFunLike.congr_fun (w.property.2.1 e _ hy).2.1 ![S u,S p,S v]
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h0 : (0 : Fin 3).removeNth ![S u,S p,S v] = ![S p,S v] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth ![S u,S p,S v] = ![S u,S v] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth ![S u,S p,S v] = ![S u,S p] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, h1, h2, show (2 : Fin 3).val = 2 by rfl, neg_one_sq, one_smul] at h
  change _ + _ + fderiv ℝ (w.val e) (S y) (S v) ![S u,S p] = (0 : ℝ) at h
  rw [← hD, ← hD, ← hD] at h
  linarith only [h]

private theorem koszul_rotate (w : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartKoszul w e y u (I • v) (I • p) = chartKoszul w e y u v p := by
  have h₁ := closed_real w e hy (I • v) (I • p) (I • u)
  have h₂ := closed_real w e hy v p (I • u)
  dsimp only at h₁ h₂
  simp only [smul_smul, I_mul_I, neg_one_smul, map_neg] at h₁ h₂
  have h₃ := metric_derivative_rotate w e hy (I • u) v (I • p)
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at h₃
  rw [chartKoszul_apply, chartKoszul_apply, metric_derivative_rotate w e hy,
    fderiv_chartRealMetric_symm w e hy (I • p) u (I • v),
    fderiv_chartRealMetric_symm w e hy p u v]
  linarith only [h₁, h₂, h₃]

/-- In a holomorphic coordinate chart, parallel transport preserves
the complex structure infinitesimally. -/
theorem IsPositiveForm.chartRealConnection_rotate (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    chartRealConnection w e y u (I • v) = I • chartRealConnection w e y u v := by
  apply (hw.chartRealMetric_invertible e hy).injective
  refine ContinuousLinearMap.ext fun p ↦ ?_
  obtain ⟨q, rfl⟩ : ∃ q : E, p = I • q :=
    ⟨-(I • p), by rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]⟩
  rw [chartRealMetric_rotate w e hy, hw.chartRealConnection_lower e hy,
    hw.chartRealConnection_lower e hy, koszul_rotate w e hy]

end LeanGeometry.Kahler

/-! # Trace of the real connection

The real trace of the Levi–Civita endomorphism in a given direction
is the logarithmic derivative of the complex determinant in that direction.
-/

namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

private theorem derivative_omega (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p : E) (u v : V) :
    let A := chartRealConnection w e y p
    fderiv ℝ (w.val e) (S y) (S p) ![u,v] =
      w.val e (S y) ![S (A (T u)),v] + w.val e (S y) ![u,S (A (T v))] := by
  intro A
  have h := hw.chartRealConnection_metric e hy p (T u) (I • (T v))
  rw [hw.chartRealConnection_rotate e hy] at h
  have hI (v : E) : I • S (I • v) = -S v := by
    rw [show S (I • v) = I • S v from rfl, smul_smul, I_mul_I, neg_one_smul]
  have hG (u v : E) : -chartRealMetric w e y u (I • v) =
      w.val e (S y) ![S u,S v] := by
    rw [← map_neg, chartRealMetric, realMetricPairing_apply, map_neg, smul_neg, hI, neg_neg]
  have hd (u v : E) : -fderiv ℝ (chartRealMetric w e) y p u (I • v) =
      fderiv ℝ (w.val e) (S y) (S p) ![S u,S v] := by
    rw [← map_neg, fderiv_chartRealMetric w e hy, map_neg, smul_neg, hI, neg_neg]
  have hh := congrArg Neg.neg h
  rw [neg_add, hd, hG, hG, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

/-- The logarithmic derivative of the complex determinant gives the
real trace of the connection. -/
theorem IsPositiveForm.chartRealConnection_trace (hw : IsPositiveForm w) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (p : E) :
    LinearMap.trace ℝ E (chartRealConnection w e y p).toLinearMap =
      fderiv ℝ (fun z ↦ Real.log (metricMatrix w e z).det.re) (S y) (S p) := by
  let A := chartRealConnection w e y p
  let D := (S).toContinuousLinearMap.comp (A.comp (T).toContinuousLinearMap)
  have h := realTrace_of_metric_pairing (B := fderiv ℝ (metricMatrix w e) (S y) (S p))
    (hw.posDef e hy) D
  have he := h (by
    intro u v
    have hc := derivative_omega hw e hy p u v
    change fderiv ℝ (w.val e) (S y) (S p) ![u,v] =
      w.val e (S y) ![D u,v] + w.val e (S y) ![u,D v] at hc
    rw [fderiv_form_eval w e hy, metricMatrix_eval w e hy, metricMatrix_eval w e hy] at hc
    linarith only [hc])
  rw [← hw.log_det_fderiv e hy, Complex.ofReal_inj] at he
  rw [he]
  exact (LinearMap.trace_conj' A.toLinearMap (S).toLinearEquiv).symm

end LeanGeometry.Kahler
