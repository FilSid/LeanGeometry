module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
import LeanGeometry.Geometry.Kahler.ShrinkerRealConnection

/-! # The kernel of the complementary form

For a positive form `w` and an arbitrary closed real (1,1)-form `b`, the kernel
of `w - b` is the fixed space of the endomorphism obtained by raising one
index of `b`. In the projection case this is precisely its image, as in
Xu–Zhang, proof of Theorem 1.2, lines 743–748.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Complex
open scoped ComplexOrder

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "T" => euclideanModelEquiv n

/-- Rotation of the second argument identifies the kernels of the real pairing
and the alternating form, including when the form is degenerate. -/
theorem chartRealMetric_kernel_iff (b : ↥(closedForms n X)) (e : Chart n X) (y u : E) :
    (∀ t : E, chartRealMetric b e y u t = 0) ↔
      ∀ v : V, b.val e (S y) ![S u, v] = 0 := by
  simp only [chartRealMetric, realMetricPairing_apply]
  constructor
  · intro h v
    simpa only [ContinuousLinearEquiv.symm_apply_apply, smul_neg, smul_smul, I_mul_I,
      neg_one_smul, neg_neg] using h (T (-(I • v)))
  · exact fun h t ↦ h _

/-- Lowering the raised index of a real (1,1)-form recovers its real pairing. -/
theorem IsPositiveForm.chartRealMetric_raised (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    chartRealMetric w e y (T (P *ᵥ S u)) v = chartRealMetric b e y u v := by
  intro P
  have hP : metricMatrix w e (S y) * P = metricMatrix b e (S y) :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hw.posDef e hy).det_pos.ne')
  rw [chartRealMetric_symm w e hy, chartRealMetric_symm b e hy]
  simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [metricMatrix_eval w e hy, metricMatrix_eval b e hy, mulVec_smul, mulVec_mulVec,
    hP, mulVec_smul]

/-- The image is orthogonal to the kernel even before idempotence is known. -/
theorem IsPositiveForm.chartRealMetric_raised_eq_zero_of_mulVec_eq_zero
    (hw : IsPositiveForm w) (b : ↥(closedForms n X)) (e : Chart n X)
    {y : E} (hy : S y ∈ e.val.target) (u v : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P *ᵥ S v = 0 → chartRealMetric w e y (T (P *ᵥ S u)) v = 0 := by
  intro P hv
  rw [hw.chartRealMetric_raised b e hy, chartRealMetric_symm b e hy,
    ← hw.chartRealMetric_raised b e hy, hv, map_zero, map_zero, _root_.zero_apply]

/-- The kernel of the difference is the fixed space of the raised form. -/
theorem IsPositiveForm.chartRealMetric_sub_kernel_iff (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u : E) :
    (∀ t : E, chartRealMetric (w - b) e y u t = 0) ↔
      ((metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)) *ᵥ S u = S u := by
  have hsub (t : E) : chartRealMetric (w - b) e y u t =
      chartRealMetric w e y u t - chartRealMetric b e y u t := by
    simp only [chartRealMetric, realMetricPairing_apply]
    rfl
  rw [← (T).injective.eq_iff, ContinuousLinearEquiv.apply_symm_apply,
    ← (hw.chartRealMetric_invertible e hy).injective.eq_iff, ContinuousLinearMap.ext_iff]
  simp only [hsub, sub_eq_zero, hw.chartRealMetric_raised b e hy,
    eq_comm (a := chartRealMetric w e y u _)]

/-- For a projection, the kernel of the complementary form is its horizontal image. -/
theorem IsPositiveForm.chartRealMetric_sub_kernel_iff_mem_range (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (u : E) :
    let P := (metricMatrix w e (S y))⁻¹ * metricMatrix b e (S y)
    P ^ 2 = P → ((∀ t : E, chartRealMetric (w - b) e y u t = 0) ↔ S u ∈ Set.range P.mulVec) := by
  intro P hp
  rw [hw.chartRealMetric_sub_kernel_iff b e hy]
  change P *ᵥ S u = S u ↔ S u ∈ Set.range P.mulVec
  refine ⟨fun h ↦ ⟨S u, h⟩, ?_⟩
  rintro ⟨v, hv⟩
  rw [← hv, mulVec_mulVec, ← sq, hp]

end LeanGeometry.Kahler
