module

public import LeanGeometry.Geometry.Kahler.InverseMetric
public import LeanGeometry.Geometry.Complex.Wirtinger
import LeanGeometry.Geometry.Kahler.FiberVarianceDerivative
import LeanGeometry.Geometry.Kahler.MetricConjugate
import LeanGeometry.Geometry.Kahler.LoweredCurvature
import LeanGeometry.Geometry.Kahler.ChernSymmetry

/-! # The vertical derivatives of a projection from a closed form

A closed real (1,1) form gives an endomorphism by raising one index.
If that endomorphism is idempotent, the antiholomorphic derivative
vanishes on pairs of vertical vectors. Both directions belong to the
pointwise kernel, without any regularity assumptions on a quotient.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Matrix Filter
open scoped ContDiff ComplexOrder Topology Matrix.Norms.Elementwise

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem metricMatrix_bar_pair (b : ↥(closedForms n X)) (e : Chart n X)
    {z : V} (hz : z ∈ e.val.target) (u v t : V) :
    star t ⬝ᵥ (wirtingerBar (metricMatrix b e) z v *ᵥ u) =
      star v ⬝ᵥ (wirtingerBar (metricMatrix b e) z t *ᵥ u) := by
  let B := metricMatrix b e
  have hd : DifferentiableAt ℝ B z := (metricMatrix_smooth b e hz).differentiableAt (by simp)
  have h (s : V) (i j : Fin n) : wirtingerBar B z s i j =
      ∑ k, star (s k) * wirtingerBar B z (Pi.single k 1) i j := by
    rw [← wirtingerBar_apply hd, ← barCoeffs_dotProduct]
    simp only [dotProduct, barCoeffs, Pi.star_apply, wirtingerBar_apply hd]
  have he (s : V) (i : Fin n) : (wirtingerBar B z s *ᵥ u) i =
      ∑ k, star (s k) * (wirtingerBar B z (Pi.single k 1) *ᵥ u) i := by
    simp only [mulVec, dotProduct]
    simp_rw [h s, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change star t ⬝ᵥ (wirtingerBar B z v *ᵥ u) = star v ⬝ᵥ (wirtingerBar B z t *ᵥ u)
  simp only [dotProduct, Pi.star_apply]
  simp_rw [he v, he t, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm]
  congr 2
  simp only [B, mulVec, dotProduct, metricMatrix_wirtingerBar b e hz, conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [metricMatrix_wirtinger_symm b e hz]

/-- The antiholomorphic derivative of a projection exchanges its image
and kernel, and it vanishes on a pair of vectors in the kernel when the
projection comes from raising one index of a closed form. -/
theorem IsPositiveForm.wirtingerBar_projection (hw : IsPositiveForm w)
    (b : ↥(closedForms n X)) (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hp : ∀ y ∈ e.val.target, let P := (metricMatrix w e y)⁻¹ * metricMatrix b e y
      P ^ 2 = P) :
    let P := fun y ↦ (metricMatrix w e y)⁻¹ * metricMatrix b e y
    DifferentiableAt ℝ P z ∧ ∀ v u : V,
      let A := wirtingerBar P z v
      A *ᵥ (P z *ᵥ u) + P z *ᵥ (A *ᵥ u) = A *ᵥ u ∧
      (P z *ᵥ v = 0 → P z *ᵥ u = 0 → A *ᵥ u = 0) := by
  intro P
  let G := metricMatrix w e
  let B := metricMatrix b e
  have hG : DifferentiableAt ℝ G z := (metricMatrix_smooth w e hz).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B z := (metricMatrix_smooth b e hz).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ (fun y ↦ (G y)⁻¹) z :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      (hw.contDiffAt_inverse_metric_entry e hz i j).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ P z := differentiableAt_matrix_mul hi hB
  have hgp : (fun y ↦ G y * P y) =ᶠ[𝓝 z] B := by
    filter_upwards [e.val.open_target.eventually_mem hz] with y hy
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr
      (hw.posDef e hy).det_pos.ne')
  have hpp : (fun y ↦ P y * P y) =ᶠ[𝓝 z] P :=
    (e.val.open_target.eventually_mem hz).mono fun y hy ↦ (sq _).symm.trans (hp y hy)
  let A := wirtingerBar P z
  have hex (v u : V) :
      A v *ᵥ (P z *ᵥ u) + P z *ᵥ (A v *ᵥ u) = A v *ᵥ u := by
    have hd := wirtingerBar_congr hpp v
    rw [wirtingerBar_matrix_mul hP hP] at hd
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec]
    exact congrArg (· *ᵥ u) hd
  refine ⟨hP, fun v u ↦ ⟨hex v u, ?_⟩⟩
  intro hv hu
  have he (s : V) : wirtingerBar B z s *ᵥ u = G z *ᵥ (A s *ᵥ u) := by
    have hd := wirtingerBar_congr hgp s
    rw [wirtingerBar_matrix_mul hG hP] at hd
    rw [← hd, add_mulVec, ← mulVec_mulVec, hu, mulVec_zero, zero_add, ← mulVec_mulVec]
  have ht (s : V) : G z *ᵥ (A s *ᵥ u) = B z *ᵥ (A s *ᵥ u) := by
    have hx := hex s u
    rw [hu, mulVec_zero, zero_add] at hx
    rw [← hgp.eq_of_nhds, ← mulVec_mulVec, hx]
  have hzero : B z *ᵥ v = 0 := by rw [← hgp.eq_of_nhds, ← mulVec_mulVec, hv, mulVec_zero]
  have htest (t : V) : star t ⬝ᵥ (G z *ᵥ (A v *ᵥ u)) = 0 := by
    rw [← he, metricMatrix_bar_pair b e hz u v t, he, ht,
      ← star_hermitian_pairing (metricMatrix_isHermitian b e hz), hzero, dotProduct_zero,
      star_zero]
  exact (hw.posDef e hz).posSemidef.dotProduct_mulVec_zero_iff.mp (htest (A v *ᵥ u)) |>
    fun h ↦ (hw.posDef e hz).mulVec_injective (h.trans (mulVec_zero _).symm)

end LeanGeometry.Kahler
