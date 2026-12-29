module

public import LeanGeometry.Geometry.Kahler.HorizontalBracket
public import LeanGeometry.Geometry.Kahler.ClosedFormKernel

/-! # Total geodesy in the regular-base argument

In Xu–Zhang, proof of Theorem 1.2, the horizontal distribution is
the kernel of a closed two-form. Its involutivity and the vertical
derivative formula imply vanishing of its second fundamental form,
first on regular charts, then by density. The calculation works for
a varying base metric and for arbitrary local horizontal fields.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Filter Matrix Set
open scoped Topology Manifold ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- The derivative of any pair of horizontal fields is horizontal at a
regular point. The projection identity is needed only at the point.
The pullback formula is local in the chart and the base pairing need
only be differentiable and positive definite at the image point. -/
theorem IsPositiveForm.chartRealCovDeriv_horizontal_of_pullback (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y)
    (hU : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (U x) t = 0)
    (hV : ∀ᶠ x in 𝓝 y, ∀ t, chartRealMetric (w - b) e x (V x) t = 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : E → B} {k : B → B →L[ℝ] B →L[ℝ] ℝ}
    (hk : DifferentiableAt ℝ k (F y)) (hs : ∀ u v, k (F y) u v = k (F y) v u)
    (hpos : ∀ t, k (F y) t t = 0 → t = 0)
    (hf : ContDiffAt ℝ 2 F y)
    (hp : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric b e x u v =
      k (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (hP : let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
          P ^ 2 = P) :
    ∀ t, chartRealMetric (w - b) e y (chartRealCovDeriv w e V y (U y)) t = 0 := by
  have hD := hw.chartRealCovDeriv_sub_half_bracket_horizontal b e hy hu hv hU hV hk hs hf hp hP
    (fun t ht ↦ hpos _ (by
      rw [← hp.self_of_nhds, ← hw.chartRealMetric_raised b e hy, ht, map_zero, map_zero,
        _root_.zero_apply]))
  intro t
  have h := (hw.chartRealMetric_sub_kernel_iff b e hy _).mpr hD t
  rw [map_sub, _root_.sub_apply, map_smul, _root_.smul_apply,
    closedForm_kernel_bracket (w - b) e hy hu hv hU hV t, smul_zero, sub_zero] at h
  exact h

/-- Tangency extends through the closure of the regular set for the
same local fields. One continuous field and one C¹ field suffice.
No regularity of a quotient at the limiting point is assumed. -/
theorem IsPositiveForm.chartRealCovDeriv_kernel_of_mem_closure (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target)
    {U V : E → E} (hu : ContinuousAt U y) (hv : ContDiffAt ℝ 1 V y)
    {A : Set E} (ha : y ∈ closure A)
    (h : ∀ x ∈ A, ∀ t, chartRealMetric b e x (chartRealCovDeriv w e V x (U x)) t = 0) :
    ∀ t, chartRealMetric b e y (chartRealCovDeriv w e V y (U y)) t = 0 := by
  intro t
  let D := fun x ↦ chartRealCovDeriv w e V x (U x)
  have hd : ContinuousAt D y :=
    ((hv.continuousAt_fderiv one_ne_zero).clm_apply hu).add
      (((hw.chartRealConnection_smooth e hy).continuousAt.clm_apply hv.continuousAt).clm_apply hu)
  have hc : ContinuousAt (fun x ↦ chartRealMetric b e x (D x) t) y :=
    ((chartRealMetric_smooth b e hy).continuousAt.clm_apply hd).clm_apply continuousAt_const
  exact closure_minimal (s := (fun x ↦ chartRealMetric b e x (D x) t) '' A)
    (t := ({0} : Set ℝ)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx t)
    isClosed_singleton (mem_closure_image hc ha)

end LeanGeometry.Kahler
