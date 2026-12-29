module

public import LeanGeometry.Geometry.Kahler.HorizontalBackwardTransition
public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
import LeanGeometry.Geometry.Kahler.HorizontalParallelConnection
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # Changing holomorphic charts of a parallel section

The real chart transition intertwines the raised endomorphisms of a
closed form. Its differential is a holomorphic isometry over the
transition map, so a parallel section stays parallel after changing
coordinates.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex Filter
open scoped Manifold ContDiff Topology ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

/-- Changing coordinates commutes with the endomorphism obtained by
raising an index of any closed form. -/
theorem IsPositiveForm.chartRealTransition_raised (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) (v : E) :
    let P := fun (r : Chart n X) (v : E) ↦
      T (((metricMatrix w r (r.val x))⁻¹ * metricMatrix b r (r.val x)) *ᵥ S v)
    P q (chartRealTransition e q x v) = chartRealTransition e q x (P e v) := by
  intro P
  have ht (r : Chart n X) (hr : x ∈ r.val.source) :
      S (T (r.val x)) ∈ r.val.target := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact r.val.map_source hr
  have hp (r : Chart n X) (hr : x ∈ r.val.source) (u p : E) :
      chartRealMetric w r (T (r.val x)) (P r u) p = chartRealMetric b r (T (r.val x)) u p := by
    have hz := r.val.map_source hr
    have hA := isUnit_iff_ne_zero.mpr (hw.posDef r hz).det_pos.ne'
    rw [chartRealMetric_symm w r (ht r hr), chartRealMetric_symm b r (ht r hr)]
    simp only [P, chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [metricMatrix_eval w r hz, metricMatrix_eval b r hz, mulVec_smul, mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left _ _ hA, mulVec_smul]
  apply (hw.chartRealMetric_invertible q (ht q hq)).injective
  refine ContinuousLinearMap.ext fun p ↦ ?_
  obtain ⟨u,rfl⟩ : ∃ u, p = chartRealTransition e q x u :=
    ⟨chartRealTransition q e x p, by
      rw [chartRealTransition_comp q e q hq he hq, chartRealTransition_self q hq]⟩
  rw [hp q hq, chartRealMetric_transition b e q he hq,
    chartRealMetric_transition w e q he hq, hp e he]

private theorem transition_smooth (e q : Chart n X) {x : X}
    (he : x ∈ e.val.source) (hq : x ∈ q.val.source) :
    ContDiffAt ℝ ∞ ((T) ∘ (q.val ∘ e.val.symm) ∘ S) (T (e.val x)) := by
  have h := chart_change_contDiffAt e q (e.val.map_source he) (by rwa [e.val.left_inv he])
  have hs : ContDiffAt ℝ ∞ (q.val ∘ e.val.symm) (S (T (e.val x))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (h.restrict_scalars ℝ).of_le (by simp)
  exact (T).contDiff.contDiffAt.comp _ (hs.comp _ (S).contDiff.contDiffAt)

private theorem transition_intertwine (hw : IsPositiveForm w)
    (e q : Chart n X) {x : X} (he : x ∈ e.val.source) (hq : x ∈ q.val.source) :
    let F := (T) ∘ (q.val ∘ e.val.symm) ∘ S
    let y := T (e.val x)
    let K := fderiv ℝ F
    ∀ u v, fderiv ℝ K y u v + chartRealConnection w q (F y) (K y u) (K y v) =
      K y (chartRealConnection w e y u v) := by
  intro F y K
  have hF : ContDiffAt ℝ 2 F y := (transition_smooth e q he hq).of_le (by simp)
  have hy : S y ∈ e.val.target := by
    rw [show y = T (e.val x) from rfl, ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source he
  have hqx : e.val.symm (S y) ∈ q.val.source := by
    rw [show y = T (e.val x) from rfl, ContinuousLinearEquiv.symm_apply_apply, e.val.left_inv he]
    exact hq
  have hz : S (F y) ∈ q.val.target := by
    simp only [F, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact q.val.map_source hqx
  have hn : ∀ᶠ z in 𝓝 y, (∀ u, K z (I • u) = I • K z u) ∧
      ∀ u, chartRealMetric w q (F z) (K z u) (K z u) = chartRealMetric w e z u u := by
    filter_upwards [(S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy),
      ((e.val.continuousAt_symm hy).comp (S).continuous.continuousAt).eventually
        (q.val.open_source.eventually_mem hqx)] with z hz hqz
    let a := e.val.symm (S z)
    have ha : a ∈ e.val.source := e.val.map_target hz
    have hb : a ∈ q.val.source := hqz
    have hza : T (e.val a) = z := by
      rw [show e.val a = S z from e.val.right_inv hz, ContinuousLinearEquiv.apply_symm_apply]
    have hK : chartRealTransition e q a = K z := by rw [chartRealTransition, hza]
    constructor
    · rw [← hK]
      exact chartRealTransition_rotate e q ha hb
    · intro u
      have h := chartRealMetric_transition w e q ha hb u u
      rw [hK, hza] at h
      exact h
  refine hw.chartRealConnection_intertwine e q F K hy hz (hF.differentiableAt two_ne_zero)
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one ?_ (hn.mono fun _ h ↦ h.2)
  filter_upwards [hn, hn.eventually_nhds, hF.eventually (by simp)] with z hr hr' hd
  intro u
  refine ⟨hr.1 u, hr.1 u, fun v ↦ ?_⟩
  have hk : DifferentiableAt ℝ K z := (hd.fderiv_right (m := 1) le_rfl).differentiableAt_one
  let L (p : E) : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E p
  have hh : L (I • u) ∘ K =ᶠ[𝓝 z] I • (L u ∘ K) := hr'.mono fun _ h ↦ h.1 u
  have h := ((L (I • u)).hasFDerivAt.comp z hk.hasFDerivAt).unique
    ((((L u).hasFDerivAt.comp z hk.hasFDerivAt).const_smul I).congr_of_eventuallyEq hh)
  have hs : ∀ r s, fderiv ℝ K z r s = fderiv ℝ K z s r := (hd.isSymmSndFDerivAt (by simp)).eq
  rw [hs _ v, hs u v]
  exact DFunLike.congr_fun h v

/-- The pushed-forward section is smooth and parallel at the corresponding
point of the other chart. -/
theorem IsPositiveForm.chartRealCovDeriv_transition (hw : IsPositiveForm w)
    (e q : Chart n X) {x : X} (he : x ∈ e.val.source) (hq : x ∈ q.val.source)
    {W : E → E} (hW : ContDiffAt ℝ ∞ W (T (e.val x)))
    (hpar : ∀ v, chartRealCovDeriv w e W (T (e.val x)) v = 0) :
    let F := (T) ∘ (q.val ∘ e.val.symm) ∘ S
    let G := (T) ∘ (e.val ∘ q.val.symm) ∘ S
    let Wq := fun z ↦ fderiv ℝ F (G z) (W (G z))
    ContDiffAt ℝ ∞ Wq (T (q.val x)) ∧
      ∀ v, chartRealCovDeriv w q Wq (T (q.val x)) v = 0 := by
  intro F G Wq
  let a := T (e.val x)
  let b := T (q.val x)
  let K := fderiv ℝ F
  let Y := fun z ↦ K z (W z)
  have hb : S b ∈ q.val.target := by
    rw [show b = T (q.val x) from rfl, ContinuousLinearEquiv.symm_apply_apply]
    exact q.val.map_source hq
  have ha : S a ∈ e.val.target := by
    rw [show a = T (e.val x) from rfl, ContinuousLinearEquiv.symm_apply_apply]
    exact e.val.map_source he
  have hF : F a = b := by
    simp only [F, a, b, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      e.val.left_inv he]
  have hG : G b = a := by
    simp only [G, a, b, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      q.val.left_inv hq]
  have hK : ContDiffAt ℝ ∞ K a :=
    (transition_smooth e q he hq).fderiv_right (m := ∞) (by simp)
  have hg : ContDiffAt ℝ ∞ G b := transition_smooth q e hq he
  have hY : ContDiffAt ℝ ∞ Y (G b) := by rw [hG]; exact hK.clm_apply hW
  refine ⟨hY.comp b hg, fun v ↦ ?_⟩
  let u := fderiv ℝ G b v
  have hi : K a u = v := by
    change chartRealTransition e q x (chartRealTransition q e x v) = _
    rw [chartRealTransition_comp q e q hq he hq, chartRealTransition_self q hq]
  have hp : fderiv ℝ W a u = -chartRealConnection w e a u (W a) := by
    have h : chartRealCovDeriv w e W a u = 0 := hpar u
    rw [chartRealCovDeriv_apply, chartRealConnection_symm w e ha] at h
    exact eq_neg_of_add_eq_zero_left h
  have hc : fderiv ℝ K a u (W a) + chartRealConnection w q (F a) (K a u) (K a (W a)) =
      K a (chartRealConnection w e a u (W a)) := transition_intertwine hw e q he hq u (W a)
  rw [hF, hi] at hc
  have hd : fderiv ℝ (Y ∘ G) b v = K a (fderiv ℝ W a u) + fderiv ℝ K a u (W a) := by
    rw [fderiv_comp b (hY.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hG]
    unfold Y
    rw [fderiv_clm_apply (hK.differentiableAt (by simp)) (hW.differentiableAt (by simp))]
    rfl
  change chartRealCovDeriv w q (Y ∘ G) b v = 0
  rw [chartRealCovDeriv_apply, hd, hp, map_neg, chartRealConnection_symm w q hb,
    Function.comp_apply, hG, add_assoc]
  exact (congrArg (-K a (chartRealConnection w e a u (W a)) + ·) hc).trans (neg_add_cancel _)

end LeanGeometry.Kahler
