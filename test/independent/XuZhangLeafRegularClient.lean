import LeanGeometry.Geometry.Kahler.HorizontalLeaves

open KAWA LeanGeometry.Kahler Matrix Filter
open scoped Topology

variable {n d : ℕ} {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  {w : ↥(closedForms n X)} {β : ↥(closedForms d Y)}

local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "D" => EuclideanSpace ℂ (Fin d)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "R" => ContinuousLinearEquiv.symm (euclideanModelEquiv d)

example (hw : IsPositiveForm w) (α : ↥(closedForms n X)) (e : Chart n X)
    {O A : Set E} (ho : IsOpen O) (ha : A ⊆ O) (ht : ∀ x ∈ O, S x ∈ e.val.target)
    (hβ : IsPositiveForm β)
    (hreg : ∀ x ∈ A, ∃ (b : Chart d Y) (F : E → D),
      R (F x) ∈ b.val.target ∧ ContDiffAt ℝ 2 F x ∧
      ∀ᶠ z in 𝓝 x, ∀ u v, chartRealMetric α e z u v =
        chartRealMetric β b (F z) (fderiv ℝ F z u) (fderiv ℝ F z v))
    (U V : E → E) (hu : ∀ x ∈ O, ContDiffAt ℝ 1 U x)
    (hv : ∀ x ∈ O, ContDiffAt ℝ 1 V x) (y : E) (hy : y ∈ O) (hd : y ∈ closure A) :
    let P := fun x : E ↦ (metricMatrix w e (S x))⁻¹ * metricMatrix α e (S x)
    (∀ x ∈ O, P x ^ 2 = P x) →
    (∀ x ∈ O, S (U x) ∈ Set.range (P x).mulVec) →
    (∀ x ∈ O, S (V x) ∈ Set.range (P x).mulVec) →
    S (VectorField.lieBracket ℝ U V y) ∈ Set.range (P y).mulVec ∧
    S (chartRealCovDeriv w e V y (U y)) ∈ Set.range (P y).mulVec := by
  intro P hid hU hV
  have hor {W : E → E} (hW : ∀ x ∈ O, S (W x) ∈ Set.range (P x).mulVec)
      (x : E) (hx : x ∈ O) :
      ∀ᶠ z in 𝓝 x, ∀ t, chartRealMetric (w - α) e z (W z) t = 0 :=
    (ho.eventually_mem hx).mono fun z hz ↦
      (hw.chartRealMetric_sub_kernel_iff_mem_range α e (ht z hz) _ (hid z hz)).mpr (hW z hz)
  constructor
  · exact (hw.chartRealMetric_sub_kernel_iff_mem_range α e (ht y hy) _ (hid y hy)).mp
      (closedForm_kernel_bracket (w - α) e (ht y hy) (hu y hy).differentiableAt_one
        (hv y hy).differentiableAt_one (hor hU y hy) (hor hV y hy))
  · apply (hw.chartRealMetric_sub_kernel_iff_mem_range α e (ht y hy) _ (hid y hy)).mp
    apply hw.chartRealCovDeriv_kernel_of_mem_closure (w - α) e (ht y hy)
      (hu y hy).continuousAt (hv y hy) hd
    intro x hx
    obtain ⟨b,F,hb,hf,hpb⟩ := hreg x hx
    have hxo := ha hx
    apply hw.chartRealCovDeriv_horizontal_of_pullback α e (ht x hxo)
      (hu x hxo).differentiableAt_one (hv x hxo).differentiableAt_one
      (hor hU x hxo) (hor hV x hxo) ((chartRealMetric_smooth β b hb).differentiableAt (by simp))
      (chartRealMetric_symm β b hb) _ hf hpb (hid x hxo)
    intro t hzero
    by_contra hne
    rw [chartRealMetric, realMetricPairing_apply] at hzero
    exact (hβ b _ hb _ ((R).map_ne_zero_iff.mpr hne)).ne' hzero

#print axioms ContinuousAlternatingMap.apply_lieBracket_eq_neg_extDeriv
#print axioms LeanGeometry.Kahler.closedForm_kernel_bracket
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_horizontal_of_pullback
#print axioms LeanGeometry.Kahler.IsPositiveForm.chartRealCovDeriv_kernel_of_mem_closure
