module

public import LeanGeometry.KahlerRicciFlow.CalabiCurvature
public import LeanGeometry.Geometry.Complex.FrameHessian
public import LeanGeometry.KahlerRicciFlow.CalabiSpace
import all LeanGeometry.KahlerRicciFlow.CalabiSpace
public import LeanGeometry.Geometry.Kahler.TraceContraction
import all LeanGeometry.KahlerRicciFlow.ChernFrame
import all LeanGeometry.KahlerRicciFlow.CalabiCurvature
import all LeanGeometry.Geometry.Kahler.CurvatureChange

/-!
# The metric part of the Calabi heat identity

In the affine holomorphic frame centered at z the mixed second derivative
of the metric is the negative lowered curvature. Its contraction therefore
equals the instantaneous velocity of the metric in the unnormalized flow.
-/

public section
namespace KAWA
open Matrix Complex Filter Set
open scoped ComplexOrder Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 800000
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem frame_wirt (G : V → Mat) (z y v : V) :
    wirtinger (chernFrame G z) y v = -((G z)⁻¹ * wirtinger G z v) := by
  let L : V →L[ℂ] Mat := LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ (G z)⁻¹ * wirtinger G z u
    map_add' := by
      intro x w
      simp only [wirtinger, smul_add, map_add, add_sub_add_comm, Matrix.mul_add]
    map_smul' := by
      intro c u
      rw [wirtinger_linear G z u c, Matrix.mul_smul]
      rfl }
  have hd : HasFDerivAt (chernFrame G z) (-L) y := by
    have h : chernFrame G z = fun u ↦ (1 + L z) - L u := by
      funext u
      change 1 - L (u - z) = _
      rw [map_sub]
      abel
    rw [h]
    exact L.hasFDerivAt.const_sub _
  rw [wirtinger_hol hd.differentiableAt,hd.fderiv]
  rfl

private theorem metric_frame_first (hg : IsKahler g) (e : Chart n X)
    (z : V) {y : V} (hy : y ∈ e.val.target) (k : Fin n) :
    let G := metricMatrix g e
    let J := chernFrame G z
    wirtinger (fun m ↦ (J m)ᴴ * G m * J m) y (Pi.single k 1) =
      (J y)ᴴ * G y * (chernSymbol g e y k * J y - chernSymbol g e z k) := by
  intro G J
  have hJ : DifferentiableAt ℂ J y := differentiable_chernFrame _ _ _
  have hs : DifferentiableAt ℝ (fun m ↦ (J m)ᴴ) y :=
    (starL ℝ).toContinuousLinearMap.differentiableAt.comp y (hJ.restrictScalars ℝ)
  have hd : DifferentiableAt ℝ G y := (metricMatrix_smooth g e hy).differentiableAt (by simp)
  have hu : IsUnit (G y).det := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hy).det_pos.ne'
  erw [wirtinger_mul (differentiableAt_matrix_mul hs hd) (hJ.restrictScalars ℝ),
    wirtinger_mul hs hd, wirtinger_adjoint_hol hJ, Matrix.zero_mul, zero_add, frame_wirt]
  have he : G y * chernSymbol g e y k = wirtinger G y (Pi.single k 1) :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hu
  change (J y)ᴴ * wirtinger G y (Pi.single k 1) * J y +
    (J y)ᴴ * G y * -(chernSymbol g e z k) = _
  rw [Matrix.mul_sub, Matrix.mul_neg, ← Matrix.mul_assoc ((J y)ᴴ * G y),
    Matrix.mul_assoc _ (G y) (chernSymbol g e y k), he, sub_eq_add_neg]

/-- Mixed derivatives in the same frame as the gradient and dissipation. -/
theorem wirtingerBar_wirtinger_chernFrame_metric (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (k l : Fin n) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    wirtingerBar (fun y ↦ wirtinger H y (Pi.single k 1)) z (Pi.single l 1) =
      -loweredCurvature g e z k l := by
  intro G J H
  let B := fun y ↦ chernSymbol g e y k
  have hj : J z = 1 := chernFrame_center _ _
  have hJ : DifferentiableAt ℂ J z := differentiable_chernFrame _ _ _
  have hr := hJ.restrictScalars ℝ
  have hs : DifferentiableAt ℝ (fun m ↦ (J m)ᴴ) z :=
    (starL ℝ).toContinuousLinearMap.differentiableAt.comp z hr
  have hd : DifferentiableAt ℝ G z := (metricMatrix_smooth g e hz).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B z := chernSymbol_differentiableAt hg e hz k
  have hBJ := differentiableAt_matrix_mul hB hr
  have he : (fun y ↦ wirtinger H y (Pi.single k 1)) =ᶠ[𝓝 z]
      fun y ↦ (J y)ᴴ * G y * (B y * J y - B z) :=
    (e.val.open_target.eventually_mem hz).mono fun _ hy ↦ metric_frame_first hg e z hy k
  have hc : wirtingerBar (fun _ : V ↦ B z) z (Pi.single l 1) = 0 := by
    simp [wirtingerBar]
  rw [wirtingerBar_congr he]
  erw [wirtingerBar_matrix_mul (differentiableAt_matrix_mul hs hd) (hBJ.sub_const (B z)),
    bar_diff hBJ (differentiableAt_const (B z)), wirtingerBar_matrix_mul hB hr, hc,
    wirtingerBar_hol hJ]
  simp only [hj, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self,
    Matrix.mul_zero, zero_add, add_zero, sub_zero]
  rw [loweredCurvature, chernCurvature, Matrix.mul_neg, neg_neg]

/-- Real Hessian contraction in the centered frame, with every factor
of the inverse metric allowed. No choice of normal coordinates is needed. -/
theorem sum_frame_hessian_chernFrame_metric (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    let G := metricMatrix g e
    let J := chernFrame G z
    let H := fun y ↦ (J y)ᴴ * G y * J y
    (∑ a : Fin n, (4 : ℝ)⁻¹ •
      (fderiv ℝ (fderiv ℝ H) z (fun i ↦ P i a) (fun i ↦ P i a) +
       fderiv ℝ (fderiv ℝ H) z (I • (fun i ↦ P i a)) (I • (fun i ↦ P i a)))) =
       -metricMatrix (ricciForm g hg) e z := by
  intro G J H
  have hs : ContDiffAt ℝ 2 H z := (smooth_moving hg g e hz).1.of_le (by simp)
  refine (sum_frame_hessian_eq_wirtingerBar hs P).trans ?_
  rw [← hP, ← ricciForm_matrix_contracted hg e hz]
  simp only [← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  exact congrArg (_ • ·) (wirtingerBar_wirtinger_chernFrame_metric hg e hz k l)

end
end KAWA
