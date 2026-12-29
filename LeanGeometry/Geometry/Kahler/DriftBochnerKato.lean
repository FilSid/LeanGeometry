module

public import LeanGeometry.Geometry.Kahler.ShrinkerRealKoszul
public import Mathlib.LinearAlgebra.Trace
import LeanGeometry.Geometry.Kahler.GradientPairing
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Pointwise Kato estimate for a Kähler chart metric

In the metric of the chart, the squared norm of a symmetric endomorphism
on a vector is bounded by the trace of its square times the squared length.
-/

public section
namespace LeanGeometry.Kahler

open KAWA

private theorem trace_nonneg_of_pairing {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (G : LinearMap.BilinForm ℝ F)
    (hs : G.IsSymm) (hp : ∀ x : F, x ≠ 0 → 0 < G x x)
    (D : F →ₗ[ℝ] F) (hD : ∀ x : F, 0 ≤ G x (D x)) : 0 ≤ LinearMap.trace ℝ F D := by
  obtain ⟨b, hb⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hs)
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply nonneg_of_mul_nonneg_left _ (hp _ (b.ne_zero i))
  have he (x : F) : G (b i) x = b.repr x i * G (b i) (b i) := by
    calc
      G (b i) x = G (b i) (∑ j, b.repr x j • b j) := by rw [b.sum_repr]
      _ = _ := by
        rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · rw [map_smul, smul_eq_mul]
        intro j _ hj
        rw [map_smul, show G (b i) (b j) = 0 from hb (Ne.symm hj), smul_zero]
  rw [← he]
  exact hD _

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)

/-- Kato's pointwise estimate in the original metric, including the zero vector. -/
theorem IsPositiveForm.chartRealMetric_apply_le_trace_sq (hw : IsPositiveForm w)
    (e : Chart n X) {y : E} (hy : S y ∈ e.val.target) (H : E →L[ℝ] E)
    (hs : ∀ p q : E, chartRealMetric w e y (H p) q = chartRealMetric w e y p (H q))
    (v : E) :
    chartRealMetric w e y (H v) (H v) ≤ chartRealMetric w e y v v *
      LinearMap.trace ℝ E (H.toLinearMap * H.toLinearMap) := by
  let G : LinearMap.BilinForm ℝ E := (chartRealMetric w e y).toLinearMap₁₂
  have hG : G.IsSymm := ⟨chartRealMetric_symm w e hy⟩
  have hp (p : E) (h : p ≠ 0) : 0 < G p p := by
    change 0 < chartRealMetric w e y p p
    rw [chartRealMetric, realMetricPairing_apply]
    exact hw e _ hy (S p) ((S).map_ne_zero_iff.mpr h)
  let D := G v v • (H.toLinearMap * H.toLinearMap) - (G (H v)).smulRight (H v)
  have hd (p : E) : 0 ≤ G p (D p) := by
    change 0 ≤ G p (G v v • H (H p) - G (H v) p • H v)
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hG.eq p (H v), ← sq, sub_nonneg]
    have h (p q : E) : G (H p) q = G p (H q) := hs p q
    rw [h v p, ← h p (H p)]
    change chartRealMetric w e y v (H p) ^ 2 ≤ chartRealMetric w e y v v *
      chartRealMetric w e y (H p) (H p)
    simp only [chartRealMetric, realMetricPairing_apply]
    exact hw.chartPairing_sq_le e hy _ _
  have ht := trace_nonneg_of_pairing G hG hp D hd
  rw [show D = G v v • (H.toLinearMap * H.toLinearMap) - (G (H v)).smulRight (H v) from rfl,
    map_sub, map_smul, LinearMap.trace_smulRight, smul_eq_mul, sub_nonneg] at ht
  exact ht

end LeanGeometry.Kahler
