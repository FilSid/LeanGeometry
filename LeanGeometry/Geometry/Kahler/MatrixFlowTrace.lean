module

public import LeanGeometry.Geometry.Kahler.PrimitiveMatrix
public import LeanGeometry.Geometry.Kahler.MetricTrace

/-! # The relative trace of two transported forms

At one time the common factor and the common change of variables
cancel. Invertibility of the transported reference matrix suffices.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix
open scoped ContDiff

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
local notation "V" => (Fin n → ℂ)

/-- Compute a relative trace on the original manifold after transport.
The two closed forms may be indefinite. -/
theorem trace_rescaledMetricMatrix (w b : ↥(closedForms n X)) (Φ : Flow ℝ X)
    (a : ℝ) (e : Chart n X) (z : V) (t : ℝ)
    (hi : IsUnit (rescaledMetricMatrix w Φ a e z t).det) :
    ((rescaledMetricMatrix w Φ a e z t)⁻¹ * rescaledMetricMatrix b Φ a e z t).trace.re =
      preferredTrace w b.val (Φ t (e.val.symm z)) := by
  let x := Φ t (e.val.symm z)
  let q := achart V x
  let J := LinearMap.toMatrix' (fderiv ℂ (q.val ∘ Φ t ∘ e.val.symm) z).toLinearMap
  let L := Real.exp (-2 * a * t) • Jᴴ
  let G := fun c ↦ metricMatrix c q (q.val x)
  have h (c : ↥(closedForms n X)) : rescaledMetricMatrix c Φ a e z t = L * G c * J := by
    dsimp only [L]
    rw [smul_mul_assoc, smul_mul_assoc]
    rfl
  rw [h, det_mul,det_mul] at hi
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hi.ne_zero))
  have hJ : IsUnit J.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hi.ne_zero)
  rw [h,h]
  simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left L _ hL, ← Matrix.mul_assoc _ _ J,
    ← Matrix.mul_assoc, trace_mul_cycle, J.mul_nonsing_inv hJ, Matrix.one_mul]
  rfl

end LeanGeometry.Kahler
