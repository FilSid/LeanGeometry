module

public import LeanGeometry.KahlerRicciFlow.CalabiInvariant
import all LeanGeometry.KahlerRicciFlow.CalabiInvariant
import Mathlib.Tactic.Abel

/-!
# A moving frame for the derivative of the Calabi energy

For KAWA Theorem 3.11 and Sherman–Weinkove §2 we use an affine
holomorphic frame with Chern connection zero at the evaluation point.
It need only be a frame in a neighborhood of that point.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
variable {n : ℕ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Change the three covariant slots, including the antiholomorphic row. -/
@[expose] def pullThree (J : Mat) (A : Fin n → Mat) (k : Fin n) : Mat :=
  Jᴴ * (∑ a, J a k • A a) * J

private def gramThree (G : Mat) (A : Fin n → Mat) : Mat :=
  Matrix.of fun l k ↦ (G⁻¹ * ((A l)ᴴ * G⁻¹ * A k)).trace

private theorem gramThree_pull {J : Mat} (hJ : IsUnit J.det) (G : Mat) (A : Fin n → Mat) :
    gramThree (Jᴴ * G * J) (pullThree J A) = Jᴴ * gramThree G A * J := by
  let Y := fun k ↦ ∑ a, J a k • A a
  have hJ' : IsUnit Jᴴ.det := by rw [det_conjTranspose]; exact hJ.star
  have he (l k : Fin n) :
      (pullThree J A l)ᴴ * (Jᴴ * G * J)⁻¹ * pullThree J A k =
        Jᴴ * ((Y l)ᴴ * G⁻¹ * Y k) * J := by
    change (Jᴴ * Y l * J)ᴴ * (Jᴴ * G * J)⁻¹ * (Jᴴ * Y k * J) = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_inv_rev,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left Jᴴ _ hJ',
      Matrix.mul_nonsing_inv_cancel_left J _ hJ]
  refine Matrix.ext fun l k ↦ ?_
  rw [gramThree, of_apply, he, trace_change_frame _ _ _ hJ,
    Matrix.mul_assoc Jᴴ, Matrix.mul_apply]
  unfold Y
  rw [conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, trace_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [gramThree, of_apply, conjTranspose_smul, conjTranspose_apply,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

/-- Invariance of the full contraction in an arbitrary invertible frame. -/
theorem traceTensorSquare_pullThree {J : Mat} (hJ : IsUnit J.det) (G : Mat) (A : Fin n → Mat) :
    traceTensorSquare (Jᴴ * G * J) (Jᴴ * G * J) (pullThree J A) = traceTensorSquare G G A := by
  change ((Jᴴ * G * J)⁻¹ * gramThree (Jᴴ * G * J) (pullThree J A)).trace =
    (G⁻¹ * gramThree G A).trace
  rw [gramThree_pull hJ, trace_change_frame _ _ _ hJ]

private def connectionAt (G : V → Mat) (z : V) : V →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ (G z)⁻¹ * wirtinger G z v
    map_add' := by
      intro x y
      simp only [wirtinger, smul_add, map_add, add_sub_add_comm, Matrix.mul_add]
    map_smul' := by
      intro c v
      simp only [wirtinger, RingHom.id_apply, smul_comm I c, map_smul, ← smul_sub,
        smul_comm (2 : ℂ)⁻¹ c, Matrix.mul_smul] }

/-- The linear term is the negative of the Chern connection at z. -/
@[expose] def chernFrame (G : V → Mat) (z y : V) : Mat :=
  1 - (G z)⁻¹ * wirtinger G z (y - z)

private theorem frame_deriv (G : V → Mat) (z : V) :
    HasFDerivAt (chernFrame G z) (-(connectionAt G z)) z := by
  let L := connectionAt G z
  have h : chernFrame G z = fun y ↦ (1 + L z) - L y := by
    funext y
    change 1 - L (y - z) = _
    rw [map_sub]
    abel
  rw [h]
  exact L.hasFDerivAt.const_sub _

theorem chernFrame_center (G : V → Mat) (z : V) : chernFrame G z z = 1 := by
  change 1 - connectionAt G z (z - z) = _
  rw [sub_self, map_zero, sub_zero]

theorem differentiableAt_chernFrame (G : V → Mat) (z : V) :
    DifferentiableAt ℝ (chernFrame G z) z :=
  (frame_deriv G z).differentiableAt

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}

/-- The connection term cancels the first metric variation. -/
theorem chernFrame_compatibility (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) :
    let G := metricMatrix g e
    let J := chernFrame G z
    (fderiv ℝ J z v)ᴴ * G z + fderiv ℝ G z v + G z * fderiv ℝ J z v = 0 := by
  intro G J
  have hp := metricMatrix_posDef hg e hz
  have hi := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have h : G z * fderiv ℝ J z v = -wirtinger G z v := by
    unfold J
    rw [(frame_deriv G z).fderiv]
    change G z * -((G z)⁻¹ * wirtinger G z v) = _
    rw [Matrix.mul_neg, Matrix.mul_nonsing_inv_cancel_left _ _ hi]
  have ht := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul, show (G z)ᴴ = G z from hp.isHermitian.eq, conjTranspose_neg,
    show (wirtinger G z v)ᴴ = wirtingerBar G z v from (metricMatrix_wirtingerBar g e hz v).symm] at ht
  rw [ht,h]
  have he : wirtingerBar G z v + wirtinger G z v = fderiv ℝ G z v := by
    unfold wirtingerBar wirtinger
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
    rfl
  exact (show ∀ a b c : Mat, a + b = c → -a + c + -b = 0 from
    fun a b c h ↦ by rw [← h]; abel) _ _ _ he

end
end KAWA
