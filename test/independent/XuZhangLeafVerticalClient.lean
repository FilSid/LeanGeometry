import LeanGeometry.Geometry.Kahler.HorizontalBracket

open KAWA LeanGeometry.Kahler Matrix Filter
open scoped Topology

variable {n d : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  {w : ↥(closedForms n X)}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "D" => EuclideanSpace ℂ (Fin d)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "R" => ContinuousLinearEquiv.symm (euclideanModelEquiv d)

example (hw : IsPositiveForm w) (α : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target)
    (β : ↥(closedForms d Y)) (b : Chart d Y) (F : E → D)
    (hb : R (F y) ∈ b.val.target) (hf : ContDiffAt ℝ 2 F y)
    (ha : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric α e x u v =
      chartRealMetric β b (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (U V : E → E) (hu : DifferentiableAt ℝ U y) (hv : DifferentiableAt ℝ V y) :
    let P := fun x : E ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix α e (S x)
    let A := chartRealCovDeriv w e V y (U y)
    let L := fderiv ℝ V y (U y) - fderiv ℝ U y (V y)
    P y ^ 2 = P y →
    (∀ t, P y *ᵥ S t = 0 → fderiv ℝ F y t = 0) →
    (∀ᶠ x in 𝓝 y, P x *ᵥ S (U x) = S (U x)) →
    (∀ᶠ x in 𝓝 y, P x *ᵥ S (V x) = S (V x)) →
    (∀ t, fderiv ℝ F y t = 0 →
      chartRealMetric w e y A t = 1 / 2 * chartRealMetric w e y L t) ∧
      (1 - P y) *ᵥ S (A - (1 / 2 : ℝ) • L) = 0 := by
  intro P A L hid hvert hU hV
  have htarget := (S).continuous.continuousAt.eventually (e.val.open_target.eventually_mem hy)
  have hU' := (htarget.and hU).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff α e hx.1 (U x)).mpr hx.2
  have hV' := (htarget.and hV).mono fun x hx ↦
    (hw.chartRealMetric_sub_kernel_iff α e hx.1 (V x)).mpr hx.2
  have hd := (chartRealMetric_smooth β b hb).differentiableAt (by simp)
  have hs := chartRealMetric_symm β b hb
  constructor
  · exact hw.chartRealCovDeriv_vertical_of_pullback α e hy hu hv hU' hV' hd hs hf ha
  · have h := hw.chartRealCovDeriv_sub_half_bracket_horizontal
      α e hy hu hv hU' hV' hd hs hf ha hid hvert
    exact (sub_mulVec _ _ _).trans (by rw [one_mulVec, sub_eq_zero] ; exact h.symm)

#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_vertical_of_koszul
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_vertical_of_pullback
#print axioms LeanGeometry.Kahler.IsPositiveForm.raised_fixed_iff_orthogonal
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_sub_half_bracket_horizontal
