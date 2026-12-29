import LeanGeometry.Geometry.Kahler.HorizontalFormKernel
import LeanGeometry.Geometry.Kahler.PullbackKoszul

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
    (hid : ((metricMatrix w e (S y))⁻¹ * metricMatrix α e (S y)) ^ 2 =
            (metricMatrix w e (S y))⁻¹ * metricMatrix α e (S y))
    (β : ↥(closedForms d Y)) (b : Chart d Y) (F : E → D)
    (hb : R (F y) ∈ b.val.target) (hf : ContDiffAt ℝ 2 F y)
    (ha : ∀ᶠ x in 𝓝 y, ∀ u v, chartRealMetric α e x u v =
      chartRealMetric β b (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) :
    (∀ u : E, (∀ v : Fin n → ℂ, (w - α).val e (S y) ![S u,v] = 0) ↔
      S u ∈ Set.range ((metricMatrix w e (S y))⁻¹ * metricMatrix α e (S y)).mulVec) ∧
    (∀ u v t : E, fderiv ℝ F y t = 0 → chartKoszul α e y u v t = 0) := by
  constructor
  · intro u
    exact (chartRealMetric_kernel_iff (w - α) e y u).symm.trans
      (hw.chartRealMetric_sub_kernel_iff_mem_range α e hy u hid)
  · intro u v t ht
    rw [chartKoszul_apply]
    exact koszul_eq_zero_of_pullback
      ((chartRealMetric_smooth α e hy).differentiableAt (by simp))
      ((chartRealMetric_smooth β b hb).differentiableAt (by simp))
      (chartRealMetric_symm β b hb) hf ha u v t ht

#print axioms LeanGeometry.Kahler.chartRealMetric_kernel_iff
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_raised
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_raised_eq_zero_of_mulVec_eq_zero
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_sub_kernel_iff
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealMetric_sub_kernel_iff_mem_range
#print axioms LeanGeometry.Kahler.fderiv_apply_apply_of_pullback
#print axioms LeanGeometry.Kahler.koszul_eq_zero_of_pullback
