module

public import LeanGeometry.KahlerRicciFlow.CalabiKato
import all LeanGeometry.KahlerRicciFlow.CurvatureContinuity
import Mathlib.Tactic.Ring

/-!
# The two derivatives in Sherman–Weinkove (2.3)–(2.5)

Write the difference of the two connections in a centered Chern frame.
At the center the holomorphic and antiholomorphic covariant derivatives
are the two Wirtinger derivatives of these components. Lowering the
output index commutes with the first derivative there.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Topology Manifold ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Tns" => (Fin n → Mat)

/-- Squared norm on tensors with one output and two input indices. -/
@[expose] def connectionSquare (G : Mat) (D : Tns) : ℝ :=
  (∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((D l)ᴴ * G * D k)).trace).re

/-- Components of the connection difference in the frame centered at z.
The input indices transform by J and the output by its inverse. -/
@[expose] def connectionDifferenceFrame (b g : ↥(closedForms n X)) (e : Chart n X)
    (z y : V) (k : Fin n) : Mat :=
  let J := chernFrame (metricMatrix g e) z y
  J⁻¹ * (∑ i, J i k • (chernSymbol g e y i - chernSymbol b e y i)) * J

private theorem lower_square {G : Mat} (hp : G.PosDef) (D : Tns) :
    (traceTensorSquare G G (fun k ↦ G * D k)).re = connectionSquare G D := by
  have hi := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [conjTranspose_mul, hp.isHermitian.eq, Matrix.mul_nonsing_inv_cancel_right G _ hi,
    ← Matrix.mul_assoc (D l)ᴴ]

private theorem diff_connection (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (k : Fin n) :
    DifferentiableAt ℝ (fun y ↦ connectionDifferenceFrame b g e z y k) z := by
  let J := chernFrame (metricMatrix g e) z
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame _ _
  have hj : IsUnit (J z).det := by rw [show J z = 1 from chernFrame_center _ _,det_one]; exact isUnit_one
  have hi : DifferentiableAt ℝ (fun y ↦ (J y)⁻¹) z :=
    ((inverse_smooth hj).differentiableAt (by simp)).comp z hJ
  exact differentiableAt_matrix_mul (differentiableAt_matrix_mul hi
    (DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_matrix_entry hJ i k).smul
      ((chernSymbol_differentiableAt hg e hz i).sub (chernSymbol_differentiableAt hb e hz i)))) hJ

private theorem lower_frame (hg : IsKahler g) (e : Chart n X) (hz : z ∈ e.val.target)
    (k : Fin n) :
    let G := metricMatrix g e
    let J := chernFrame G z
    (fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y) k) =ᶠ[𝓝 z]
      fun y ↦ ((J y)ᴴ * G y * J y) * connectionDifferenceFrame b g e z y k := by
  intro G J
  have hd : ContinuousAt (fun y ↦ (J y).det) z :=
    (continuous_id (X := Mat)).matrix_det.continuousAt.comp
      (differentiableAt_chernFrame G z).continuousAt
  have hn : (J z).det ≠ 0 := by rw [show J z = 1 from chernFrame_center G z, det_one]; exact one_ne_zero
  filter_upwards [e.val.open_target.eventually_mem hz,hd.eventually_ne hn] with y hy hj
  have hi := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hg e hy).det_pos.ne'
  let D := fun i ↦ chernSymbol g e y i - chernSymbol b e y i
  have he (i : Fin n) : relativeMetricDerivative b g e y i = G y * D i := by
    unfold D G relativeMetricDerivative chernSymbol
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left _ _ hi]
  change (J y)ᴴ * (∑ i, J y i k • relativeMetricDerivative b g e y i) * J y =
    ((J y)ᴴ * G y * J y) * ((J y)⁻¹ * (∑ i, J y i k • D i) * J y)
  simp only [he, ← Matrix.mul_smul, ← Matrix.mul_sum, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hj)]

/-- The real directional energy is the squared derivative norm of the
connection difference, with the output index raised. -/
theorem calabiDirectionSq_connection (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    calabiDirectionSq b g e z v = connectionSquare (metricMatrix g e z)
      (fderiv ℝ (connectionDifferenceFrame b g e z) z v) := by
  let G := metricMatrix g e
  let J := chernFrame G z
  let H := fun y ↦ (J y)ᴴ * G y * J y
  let B := fun y ↦ pullThree (J y) (relativeMetricDerivative b g e y)
  let D := connectionDifferenceFrame b g e z
  have hj : J z = 1 := chernFrame_center G z
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame G z
  have hG : DifferentiableAt ℝ G z := (metricMatrix_smooth g e hz).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H z := by
    let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
    exact differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (L.differentiableAt.comp z hJ) hG) hJ
  have hf : fderiv ℝ H z = 0 :=
    fderiv_frame_eq_zero hG hJ hj (chernFrame_compatibility hg e hz)
  have h0 : H z = G z := by unfold H; rw [hj,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hd : ∀ k, DifferentiableAt ℝ (fun y ↦ D y k) z := diff_connection hb hg e hz
  have hd' : DifferentiableAt ℝ D z := differentiableAt_pi.mpr hd
  have he (k : Fin n) : (fun y ↦ B y k) =ᶠ[𝓝 z] (fun y ↦ H y * D y k) :=
    lower_frame hg e hz k
  have hb' : DifferentiableAt ℝ B z := differentiableAt_pi.mpr fun k ↦
    (differentiableAt_matrix_mul hH (hd k)).congr_of_eventuallyEq (he k)
  have hid : fderiv ℝ B z v = fun k ↦ G z * (fderiv ℝ D z v k) := by
    funext k
    have h := congrArg (fun L : V →L[ℝ] Mat ↦ L v) ((he k).fderiv_eq (𝕜 := ℝ))
    rw [fderiv_matrix_mul_apply hH (hd k), hf, _root_.zero_apply,
      Matrix.zero_mul, zero_add, h0] at h
    erw [fderiv_apply hb' k, fderiv_apply hd' k] at h
    exact h
  change (traceTensorSquare (G z) (G z) (fderiv ℝ B z v)).re = _
  rw [hid]
  exact lower_square (metricMatrix_posDef hg e hz) _

private theorem split_square (G : Mat) (B : V → Tns) (z v : V) :
    (connectionSquare G (fderiv ℝ B z v) + connectionSquare G (fderiv ℝ B z (I • v))) / 2 =
      connectionSquare G (wirtinger B z v) + connectionSquare G (wirtingerBar B z v) := by
  let q := fun A : Tns ↦ ∑ k, ∑ l, G⁻¹ k l * (G⁻¹ * ((A l)ᴴ * G * A k)).trace
  let A := fderiv ℝ B z v
  let D := fderiv ℝ B z (I • v)
  have h : q (wirtinger B z v) + q (wirtingerBar B z v) = (q A + q D) / 2 := by
    unfold q wirtinger wirtingerBar
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [A, D, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, conjTranspose_smul,
      conjTranspose_sub, conjTranspose_add, star_inv₀, star_ofNat, Complex.star_def,
      Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_sub, trace_smul, trace_add, trace_sub, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring_nf
    rfl
  have hr := congrArg Complex.re h
  rw [add_re, Complex.div_ofNat_re, add_re] at hr
  exact hr.symm

/-- The dissipation in the cutoff proof is the sum of the two squared
covariant derivative norms when the columns of P form a unitary frame
for the metric. The paired directional identity holds for every P. -/
theorem calabiDissipation_connection (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (P : Mat) :
    let G := metricMatrix g e z
    let D := connectionDifferenceFrame b g e z
    calabiDissipation b g e z P =
      (∑ a, connectionSquare G (wirtinger D z (fun i ↦ P i a))) +
        ∑ a, connectionSquare G (wirtingerBar D z (fun i ↦ P i a)) := by
  intro G D
  rw [calabiDissipation, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [calabiDirectionSq_connection hb hg e hz, calabiDirectionSq_connection hb hg e hz]
  exact split_square G D z _

end
end KAWA
