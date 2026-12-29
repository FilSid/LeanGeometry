module

public import LeanGeometry.Geometry.Kahler.DriftBochnerDivergence
public import LeanGeometry.Geometry.Kahler.PullbackKoszul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! # The vertical part of the Levi-Civita derivative

For horizontal fields it is half the vertical part of their bracket.
The coordinate calculation allows the horizontal fields to vary along
a fiber. Neither field has to descend to the base.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

private theorem kernel_deriv (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) {U : E → E} (hu : DifferentiableAt ℝ U y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric b e x (U x) t = 0) (p t : E) :
    fderiv ℝ (chartRealMetric b e) y p (U y) t =
      -chartRealMetric b e y (fderiv ℝ U y p) t := by
  have he : (fun x ↦ chartRealMetric b e x (U x)) =ᶠ[𝓝 y] fun _ ↦ 0 :=
    hU.mono fun _ h ↦ ContinuousLinearMap.ext h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply ((chartRealMetric_smooth b e hy).differentiableAt (by simp)) hu,
    fderiv_const_apply] at hd
  have h := DFunLike.congr_fun (DFunLike.congr_fun hd p) t
  change chartRealMetric b e y (fderiv ℝ U y p) t +
    fderiv ℝ (chartRealMetric b e) y p (U y) t = 0 at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

private theorem koszul_sub (w b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v p : E) :
    chartKoszul (w - b) e y u v p = chartKoszul w e y u v p - chartKoszul b e y u v p := by
  have he : chartRealMetric (w - b) e = fun x ↦ chartRealMetric w e x - chartRealMetric b e x :=
    funext fun x ↦ map_sub realMetricPairing (w.val e (S x)) (b.val e (S x))
  simp only [chartKoszul_apply, he,
    fderiv_fun_sub ((chartRealMetric_smooth w e hy).differentiableAt (by simp))
      ((chartRealMetric_smooth b e hy).differentiableAt (by simp))]
  let G := fderiv ℝ (chartRealMetric w e) y
  let H := fderiv ℝ (chartRealMetric b e) y
  change (G u p v - H u p v) + (G v p u - H v p u) - (G p u v - H p u v) =
    (G u p v + G v p u - G p u v) - (H u p v + H v p u - H p u v)
  ring

/-- O'Neill's vertical derivative formula, testing against any vector
in the kernel of the base tensor for which its Koszul term vanishes.
For a pullback tensor both conditions hold on every vertical vector. -/
theorem IsPositiveForm.chartRealCovDeriv_vertical_of_koszul (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    (t : E) (ht : ∀ p, chartRealMetric b e y t p = 0)
    (hk : chartKoszul b e y (U y) (V y) t = 0) :
    chartRealMetric w e y (chartRealCovDeriv w e V y (U y)) t =
      1 / 2 * chartRealMetric w e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t := by
  have h (p : E) : chartRealMetric (w - b) e y p t = chartRealMetric w e y p t := by
    rw [chartRealMetric_symm _ e hy p, chartRealMetric_symm w e hy p]
    change realMetricPairing (w.val e (S y) - b.val e (S y)) t p = _
    rw [map_sub, _root_.sub_apply, _root_.sub_apply]
    exact sub_eq_self.mpr (ht p)
  have he := koszul_sub w b e hy (U y) (V y) t
  rw [hk, sub_zero, chartKoszul_apply, fderiv_chartRealMetric_symm _ e hy (U y) t,
    fderiv_chartRealMetric_symm _ e hy (V y) t,
    kernel_deriv _ e hy hv hV, kernel_deriv _ e hy hu hU, kernel_deriv _ e hy hu hU,
    chartRealMetric_symm _ e hy _ (V y), hV.self_of_nhds, h, h] at he
  rw [chartRealCovDeriv_apply, map_add, _root_.add_apply, chartRealConnection_symm w e hy,
    hw.chartRealConnection_lower e hy, map_sub, _root_.sub_apply]
  linarith only [he]

/-- The vertical part of the covariant derivative of arbitrary local
horizontal fields, paired against each vertical vector. The base
metric can vary. No regularity of the fibers beyond the displayed
differential identities is needed. -/
theorem IsPositiveForm.chartRealCovDeriv_vertical_of_pullback (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {k : B → B →L[ℝ] B →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k (F y)) (hs : ∀ u v, k (F y) u v = k (F y) v u)
    (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric b e x u v =
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (t : E) (ht : fderiv ℝ F y t = 0) :
    chartRealMetric w e y (chartRealCovDeriv w e V y (U y)) t =
      1 / 2 * chartRealMetric w e y (fderiv ℝ V y (U y) - fderiv ℝ U y (V y)) t := by
  refine hw.chartRealCovDeriv_vertical_of_koszul b e hy hu hv hU hV t ?_ ?_
  · intro p
    rw [hp.self_of_nhds, ht, map_zero]
    rfl
  exact koszul_eq_zero_of_pullback ((chartRealMetric_smooth b e hy).differentiableAt (by simp))
    hk hs hf hp _ _ t ht

end LeanGeometry.Kahler
