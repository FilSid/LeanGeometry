module

public import LeanGeometry.KahlerRicciFlow.ChernFrame
public import LeanGeometry.KahlerRicciFlow.KatoDirection
public import LeanGeometry.KahlerRicciFlow.KatoFrame
public import LeanGeometry.KahlerRicciFlow.KatoGradient
import all LeanGeometry.Geometry.Kahler.TraceDerivatives
import Mathlib.Tactic.Linarith

/-!
# Kato inequality for the Calabi energy

Use the moving frame at a single point for all three covariant slots.
Pair each real direction with its rotation to recover the complex
normalization in Sherman–Weinkove, §2. No evolution inequality is used.
-/

public section
namespace KAWA
open Matrix Complex Set Filter
open scoped Topology Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.Elementwise
noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] [T2Space X] [CompactSpace X]
  {g b : ↥(closedForms n X)} {z : Fin n → ℂ}
local notation "V" => (Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem differentiable_pull {J : V → Mat} {A : V → Fin n → Mat}
    (hJ : DifferentiableAt ℝ J z) (hA : ∀ k, DifferentiableAt ℝ (fun y ↦ A y k) z) :
    DifferentiableAt ℝ (fun y ↦ pullThree (J y) (A y)) z := by
  let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
  have hs : DifferentiableAt ℝ (fun y ↦ (J y)ᴴ) z := L.differentiableAt.comp z hJ
  refine differentiableAt_pi.mpr fun k ↦ ?_
  exact differentiableAt_matrix_mul (differentiableAt_matrix_mul hs
    (DifferentiableAt.fun_sum fun a _ ↦
      (differentiableAt_matrix_entry hJ a k).smul (hA a))) hJ

/-- Squared norm of one covariant derivative in a real direction, using
the centered Chern frame for the three indices of ∇ᵇg. -/
@[expose] def calabiDirectionSq (b g : ↥(closedForms n X)) (e : Chart n X) (z v : V) : ℝ :=
  let G := metricMatrix g e
  let B := fun y ↦ pullThree (chernFrame G z y) (relativeMetricDerivative b g e y)
  (traceTensorSquare (G z) (G z) (fderiv ℝ B z v)).re

theorem calabiDirectionSq_nonneg (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (v : V) : 0 ≤ calabiDirectionSq b g e z v := by
  have hp := metricMatrix_posDef hg e hz
  exact (Complex.nonneg_iff.mp (traceTensorSquare_nonneg hp hp _)).1

/-- Directional Kato inequality, including the zero set of the tensor. -/
theorem sq_deriv_calabiEnergy_le (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) (v : V) :
    (fderiv ℝ (calabiEnergy b g e) z v) ^ 2 ≤
      4 * calabiEnergy b g e z * calabiDirectionSq b g e z v := by
  let G := metricMatrix g e
  let A := relativeMetricDerivative b g e
  let J := chernFrame G z
  let B := fun y ↦ pullThree (J y) (A y)
  let H := fun y ↦ (J y)ᴴ * G y * J y
  have hj : J z = 1 := chernFrame_center G z
  have hJ : DifferentiableAt ℝ J z := differentiableAt_chernFrame G z
  have hG : DifferentiableAt ℝ G z := (metricMatrix_smooth g e hz).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B z :=
    differentiable_pull (A := A) hJ (relativeMetricDerivative_differentiableAt hb g e hz)
  have hp : (H z).PosDef := by
    unfold H
    rw [hj, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact metricMatrix_posDef hg e hz
  have hH : DifferentiableAt ℝ H z := by
    let L : Mat →L[ℝ] Mat := (starL ℝ).toContinuousLinearMap
    exact differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (L.differentiableAt.comp z hJ) hG) hJ
  have hf : fderiv ℝ H z = 0 :=
    fderiv_frame_eq_zero hG hJ hj (chernFrame_compatibility hg e hz)
  have he : calabiEnergy b g e =ᶠ[𝓝 z]
      fun y ↦ (traceTensorSquare (H y) (H y) (B y)).re := by
    have hdet : ContinuousAt (fun y ↦ (J y).det) z :=
      (continuous_id (X := Mat)).matrix_det.continuousAt.comp hJ.continuousAt
    filter_upwards [hdet.eventually_ne (show (J z).det ≠ 0 by rw [hj,det_one]; exact one_ne_zero)]
      with y hy
    exact congrArg Complex.re (traceTensorSquare_pullThree (isUnit_iff_ne_zero.mpr hy)
      (G y) (A y)).symm
  have h0 : H z = G z := by unfold H; rw [hj,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  rw [he.fderiv_eq (𝕜 := ℝ), he.eq_of_nhds, fderiv_traceTensorSquare_eq_of_flat_jet hH hB hp hf,
    h0]
  exact sq_deriv_traceTensorSquare_le (metricMatrix_posDef hg e hz) hB v
/-- Half the sum of the real directional squares along the columns of
an inverse-metric factor and their rotations by I. -/
@[expose] def calabiDissipation (b g : ↥(closedForms n X)) (e : Chart n X) (z : V)
    (P : Mat) : ℝ :=
  ∑ a : Fin n, (calabiDirectionSq b g e z (fun i ↦ P i a) +
    calabiDirectionSq b g e z (I • (fun i ↦ P i a))) / 2

theorem calabiDissipation_nonneg (hg : IsKahler g) (e : Chart n X)
    (hz : z ∈ e.val.target) (P : Mat) : 0 ≤ calabiDissipation b g e z P := by
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (add_nonneg (calabiDirectionSq_nonneg hg e hz _)
    (calabiDirectionSq_nonneg hg e hz _)) zero_le_two

/-- The same inverse metric is used for the gradient and the two groups
of spatial derivatives. This is valid for every inverse-metric factor. -/
theorem gradientNormSq_calabiFunction_le (hb : IsKahler b) (hg : IsKahler g)
    (e : Chart n X) (hz : z ∈ e.val.target) {P : Mat} (hP : (metricMatrix g e z)⁻¹ = P * Pᴴ) :
    gradientNormSq hg (calabiFunction hb hg) (e.val.symm z) ≤
      2 * calabiFunction hb hg (e.val.symm z) * calabiDissipation b g e z P := by
  have he : (calabiFunction hb hg ∘ e.val.symm) =ᶠ[𝓝 z] calabiEnergy b g e :=
    (e.val.open_target.eventually_mem hz).mono fun _ h ↦ calabiFunction_apply hb hg e h
  rw [gradientNormSq_frame hg _ e hz hP, calabiFunction_apply hb hg e hz]
  rw [he.fderiv_eq (𝕜 := ℝ), calabiDissipation, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  let v : V := fun i ↦ P i a
  have h1 := sq_deriv_calabiEnergy_le hb hg e hz v
  have h2 := sq_deriv_calabiEnergy_le hb hg e hz (I • v)
  change ((fderiv ℝ (calabiEnergy b g e) z v)^2 +
    (fderiv ℝ (calabiEnergy b g e) z (I • v))^2) / 4 ≤
    2 * calabiEnergy b g e z * ((calabiDirectionSq b g e z v +
      calabiDirectionSq b g e z (I • v)) / 2)
  linarith only [h1,h2]

end
end KAWA
