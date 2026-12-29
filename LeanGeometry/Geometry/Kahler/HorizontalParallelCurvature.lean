module

public import LeanGeometry.Geometry.Kahler.HorizontalParallelConnection
public import LeanGeometry.Geometry.Kahler.ShrinkerRealCurvature
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-! # Curvature transport by a holomorphic fiber isometry

The curvature of the real chart connection intertwines with a family
of complex-linear isometries over a holomorphic map. The two direction
arguments are transported by the differential of the base map. The
third argument is transported by the isometry.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex Filter
open scoped Topology

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "EndR" => (E →L[ℝ] E)
local notation "Symb" => (E →L[ℝ] EndR)

private theorem connection_deriv {A B : E → Symb} {F : E → E} {K : E → EndR} {y : E}
    (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B (F y))
    (hF : ContDiffAt ℝ 2 F y) (hK : ContDiffAt ℝ 2 K y)
    (he : ∀ᶠ x in 𝓝 y, ∀ v p, fderiv ℝ K x v p +
      B (F x) (fderiv ℝ F x v) (K x p) = K x (A x v p))
    (u v p : E) :
    let Z := fderiv ℝ F
    let L := fderiv ℝ K
    K y (fderiv ℝ A y u v p) = fderiv ℝ L y u v p +
      (B (F y) (Z y v) (L y u p) + (B (F y) (fderiv ℝ Z y u v) (K y p) +
        fderiv ℝ B (F y) (Z y u) (Z y v) (K y p))) - L y u (A y v p) := by
  intro Z L
  let Y := ContinuousLinearMap.apply ℝ E p
  let V := ContinuousLinearMap.apply ℝ E v
  let W := ContinuousLinearMap.apply ℝ EndR v
  have hdF := (hF.differentiableAt two_ne_zero).hasFDerivAt
  have hdK := (hK.differentiableAt two_ne_zero).hasFDerivAt
  have hdZ := (hF.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have hdL := (hK.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  have hl := (Y.hasFDerivAt.comp y (W.hasFDerivAt.comp y hdL)).add
    (((hB.hasFDerivAt.comp y hdF).clm_apply (V.hasFDerivAt.comp y hdZ)).clm_apply
      (Y.hasFDerivAt.comp y hdK))
  have hAVP := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply
    (hasFDerivAt_const p y))
  have hr := hdK.clm_apply hAVP
  have h := DFunLike.congr_fun
    (hl.unique (hr.congr_of_eventuallyEq (he.mono fun _ hx ↦ hx v p))) u
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    _root_.zero_apply, map_zero, zero_add] at h
  exact eq_sub_iff_add_eq.mpr h.symm

/-- Curvature is natural for a holomorphic family of tangent isometries,
including over a base map with singular differential. -/
theorem IsPositiveForm.chartRealCurvature_intertwine (hw : IsPositiveForm w)
    (e q : Chart n X) (F : E → E) (K : E → E →L[ℝ] E) {y : E}
    (hy : S y ∈ e.val.target) (hq : S (F y) ∈ q.val.target)
    (hF : ContDiffAt ℝ 2 F y) (hK : ContDiffAt ℝ 2 K y)
    (hrot : ∀ᶠ x in 𝓝 y, ∀ u,
      fderiv ℝ F x (I • u) = I • fderiv ℝ F x u ∧ K x (I • u) = I • K x u ∧
      ∀ v, fderiv ℝ K x (I • u) v = I • fderiv ℝ K x u v)
    (hmet : ∀ᶠ x in 𝓝 y, ∀ v,
      chartRealMetric w q (F x) (K x v) (K x v) = chartRealMetric w e x v v)
    (u v p : E) :
    K y (chartRealCurvature w e y u v p) =
      chartRealCurvature w q (F y) (fderiv ℝ F y u) (fderiv ℝ F y v) (K y p) := by
  let A := chartRealConnection w e
  let B := chartRealConnection w q
  have he : ∀ᶠ x in 𝓝 y, ∀ r s, fderiv ℝ K x r s +
      B (F x) (fderiv ℝ F x r) (K x s) = K x (A x r s) := by
    filter_upwards [hrot.eventually_nhds, hmet.eventually_nhds,
      hF.eventually (by simp), hK.eventually (by simp),
      (S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy),
      ((S).continuous.continuousAt.comp hF.continuousAt).eventually
        (q.val.open_target.eventually_mem hq)] with x hr hm hf hk hx hx'
    exact hw.chartRealConnection_intertwine e q F K hx hx'
      (hf.differentiableAt two_ne_zero) (hk.differentiableAt two_ne_zero) hr hm
  have hA : DifferentiableAt ℝ A y :=
    (hw.chartRealConnection_smooth e hy).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B (F y) :=
    (hw.chartRealConnection_smooth q hq).differentiableAt (by simp)
  have h := connection_deriv hA hB hF hK he
  have hd (r s : E) : fderiv ℝ K y r s =
      K y (A y r s) - B (F y) (fderiv ℝ F y r) (K y s) :=
    eq_sub_iff_add_eq.mpr (he.self_of_nhds r s)
  dsimp only [A, B] at h hd
  simp only [chartRealCurvature_apply, map_sub, map_add, h, hd,
    (hK.isSymmSndFDerivAt (by norm_num)).eq u v, (hF.isSymmSndFDerivAt (by norm_num)).eq u v]
  abel

end LeanGeometry.Kahler
