module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealConnection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! # The real connection under a holomorphic isometry of tangent fibers

Let a holomorphic family of complex-linear maps over a holomorphic
base map be isometric for the two chart metrics. The base differential
can differ from the isometry. Differentiating the metric identity makes
the difference of the two connections skew-adjoint, while rotating the
direction makes it self-adjoint as well.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

private theorem polarize_isometry (w : ↥(closedForms n X)) (e q : Chart n X)
    {y z : E} (hy : S y ∈ e.val.target) (hz : S z ∈ q.val.target) (K : E →L[ℝ] E)
    (h : ∀ v, chartRealMetric w q z (K v) (K v) = chartRealMetric w e y v v) (v p : E) :
    chartRealMetric w q z (K v) (K p) = chartRealMetric w e y v p := by
  have he := h (v + p)
  simp only [map_add, _root_.add_apply] at he
  rw [h v, h p, chartRealMetric_symm w q hz (K p) (K v),
    chartRealMetric_symm w e hy p v] at he
  linarith only [he]

private theorem deriv_pair (hw : IsPositiveForm w) (q : Chart n X)
    {F U V : E → E} {y : E} (hy : S (F y) ∈ q.val.target)
    (hF : DifferentiableAt ℝ F y) (hU : DifferentiableAt ℝ U y) (hV : DifferentiableAt ℝ V y)
    (u : E) :
    let g := chartRealMetric w q (F y)
    let A := chartRealConnection w q (F y) (fderiv ℝ F y u)
    fderiv ℝ (fun x ↦ (chartRealMetric w q ∘ F) x (U x) (V x)) y u =
      g (fderiv ℝ U y u + A (U y)) (V y) + g (U y) (fderiv ℝ V y u + A (V y)) := by
  have hg := (chartRealMetric_smooth w q hy).differentiableAt (by simp)
  have hd := hg.comp y hF
  dsimp only
  rw [fderiv_clm_apply (hd.clm_apply hU) hV, fderiv_clm_apply hd hU,
    fderiv_comp y hg hF]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, hw.chartRealConnection_metric q hy, map_add]
  abel

private theorem isometry_deriv (hw : IsPositiveForm w) (e q : Chart n X)
    (F : E → E) (K : E → E →L[ℝ] E) {y : E}
    (hy : S y ∈ e.val.target) (hq : S (F y) ∈ q.val.target)
    (hF : DifferentiableAt ℝ F y) (hK : DifferentiableAt ℝ K y)
    (hm : ∀ᶠ x in 𝓝 y, ∀ v, chartRealMetric w q (F x) (K x v) (K x v) =
      chartRealMetric w e x v v) (u v p : E) :
    let A := fun a ↦ fderiv ℝ K y u a +
      chartRealConnection w q (F y) (fderiv ℝ F y u) (K y a) -
      K y (chartRealConnection w e y u a)
    chartRealMetric w q (F y) (A v) (K y p) + chartRealMetric w q (F y) (K y v) (A p) = 0 := by
  have he : (fun x ↦ (chartRealMetric w q ∘ F) x (K x v) (K x p)) =ᶠ[𝓝 y]
      (fun x ↦ chartRealMetric w e x v p) := by
    filter_upwards [hm, (S).continuous.continuousAt.eventually
      (e.val.open_target.eventually_mem hy),
      ((S).continuous.continuousAt.comp hF.continuousAt).eventually
        (q.val.open_target.eventually_mem hq)] with x hx he he'
    exact polarize_isometry w e q he he' (K x) hx v p
  have hd := deriv_pair hw q hq hF (hK.clm_apply (differentiableAt_const v))
    (hK.clm_apply (differentiableAt_const p)) u
  have hg := (chartRealMetric_smooth w e hy).differentiableAt (by simp)
  dsimp only at hd ⊢
  rw [he.fderiv_eq, fderiv_clm_apply (hg.clm_apply (differentiableAt_const v))
    (differentiableAt_const p), fderiv_clm_apply hg (differentiableAt_const v),
    fderiv_clm_apply hK (differentiableAt_const v),
    fderiv_clm_apply hK (differentiableAt_const p)] at hd
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, _root_.zero_apply, map_zero, zero_add,
    hw.chartRealConnection_metric e hy] at hd
  rw [map_sub, _root_.sub_apply, map_sub, polarize_isometry w e q hy hq _ hm.self_of_nhds,
    polarize_isometry w e q hy hq _ hm.self_of_nhds]
  linarith only [hd]

private theorem fderiv_rotate {K : E → E →L[ℝ] E} {y : E}
    (hK : DifferentiableAt ℝ K y)
    (hrot : ∀ᶠ x in 𝓝 y, ∀ v, K x (I • v) = I • K x v) (u v : E) :
    fderiv ℝ K y u (I • v) = I • fderiv ℝ K y u v := by
  let L (p : E) : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E p
  have he : L (I • v) ∘ K =ᶠ[𝓝 y] I • (L v ∘ K) := hrot.mono fun _ h ↦ h v
  have h := ((L (I • v)).hasFDerivAt.comp y hK.hasFDerivAt).unique
    ((((L v).hasFDerivAt.comp y hK.hasFDerivAt).const_smul I).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h u

/-- A holomorphic isometry between the tangent fibers along a holomorphic
base map preserves the two chart connections. Only the diagonal metric
identity is needed, and the base map need not be invertible. -/
theorem IsPositiveForm.chartRealConnection_intertwine (hw : IsPositiveForm w)
    (e q : Chart n X) (F : E → E) (K : E → E →L[ℝ] E) {y : E}
    (hy : S y ∈ e.val.target) (hq : S (F y) ∈ q.val.target)
    (hF : DifferentiableAt ℝ F y) (hK : DifferentiableAt ℝ K y)
    (hrot : ∀ᶠ x in 𝓝 y, ∀ u,
      fderiv ℝ F x (I • u) = I • fderiv ℝ F x u ∧ K x (I • u) = I • K x u ∧
      ∀ v, fderiv ℝ K x (I • u) v = I • fderiv ℝ K x u v)
    (hmet : ∀ᶠ x in 𝓝 y, ∀ v,
      chartRealMetric w q (F x) (K x v) (K x v) = chartRealMetric w e x v v)
    (u v : E) :
    fderiv ℝ K y u v + chartRealConnection w q (F y) (fderiv ℝ F y u) (K y v) =
      K y (chartRealConnection w e y u v) := by
  have hi : Function.Injective (K y) := by
    apply (injective_iff_map_eq_zero (K y)).mpr
    intro p hp
    by_contra hn
    have h := hmet.self_of_nhds p
    rw [hp, map_zero, chartRealMetric, realMetricPairing_apply] at h
    exact (hw e _ hy (S p) ((S).map_ne_zero_iff.mpr hn)).ne h
  have hs : Function.Surjective (K y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  let A := fun r p ↦ fderiv ℝ K y r p +
    chartRealConnection w q (F y) (fderiv ℝ F y r) (K y p) -
    K y (chartRealConnection w e y r p)
  have hr (p : E) := hrot.self_of_nhds p
  have h₁ (r p : E) : A (I • r) p = I • A r p := by
    unfold A
    rw [(hr r).2.2, (hr r).1, chartRealConnection_symm w q hq,
      hw.chartRealConnection_rotate q hq, chartRealConnection_symm w q hq,
      chartRealConnection_symm w e hy, hw.chartRealConnection_rotate e hy,
      (hr _).2.1, chartRealConnection_symm w e hy, smul_sub, smul_add]
  have h₂ (r p : E) : A r (I • p) = I • A r p := by
    unfold A
    rw [fderiv_rotate hK (hrot.mono fun _ h s ↦ (h s).2.1), (hr p).2.1,
      hw.chartRealConnection_rotate q hq, hw.chartRealConnection_rotate e hy,
      (hr _).2.1, smul_sub, smul_add]
  have hk (r p : E) :
      chartRealMetric w q (F y) (A r v) (K y p) +
        chartRealMetric w q (F y) (K y v) (A r p) = 0 :=
    isometry_deriv hw e q F K hy hq hF hK hmet r v p
  apply sub_eq_zero.mp
  change A u v = 0
  apply (hw.chartRealMetric_invertible q hq).injective
  refine ContinuousLinearMap.ext fun t ↦ ?_
  obtain ⟨p,rfl⟩ := hs t
  have h := hk (I • u) (I • p)
  rw [h₁, h₁, h₂, (hr p).2.1, chartRealMetric_rotate w q hq,
    smul_smul, I_mul_I, neg_one_smul, map_neg] at h
  rw [map_zero, _root_.zero_apply]
  linarith only [h, hk u p]

end LeanGeometry.Kahler
