module

public import LeanGeometry.Geometry.Kahler.DriftBochnerHessian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # Holomorphic coordinates from rotated gradients

When the gradient of the imaginary part is the rotation of the gradient
of the real part, the two functions form a holomorphic function. The
derivative on an orthonormal family of gradients can then be read from
the real pairings.
-/

public section
namespace LeanGeometry.Kahler

open KAWA Complex
open scoped Manifold ContDiff

variable {n d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω X] {w : ↥(closedForms n X)}
local notation "V" => (Fin n → ℂ)
local notation "T" => euclideanModelEquiv n
local notation "S" => ContinuousLinearEquiv.symm (euclideanModelEquiv n)
local notation "FunR" => C^∞⟮𝓘(ℝ, V), X; ℝ⟯

private theorem differential (hw : IsPositiveForm w) (s r : FunR)
    (e : Chart n X) {z : V} (hz : z ∈ e.val.target)
    (hr : hw.chartGradient r e z = I • hw.chartGradient s e z) :
    let F := fun y ↦ (s (e.val.symm y) : ℂ) + I * (r (e.val.symm y) : ℂ)
    DifferentiableAt ℂ F z ∧ ∀ v, fderiv ℂ F z v =
      (fderiv ℝ (s ∘ e.val.symm) z v : ℂ) + I * (fderiv ℝ (r ∘ e.val.symm) z v : ℂ) := by
  intro F
  let A := fderiv ℝ (s ∘ e.val.symm) z
  let B := fderiv ℝ (r ∘ e.val.symm) z
  let D := ofRealCLM.comp A + I • ofRealCLM.comp B
  have hD : HasFDerivAt F D z := by
    have h (u : FunR) := ofRealCLM.hasFDerivAt.comp z
      ((smooth_in_chart u e hz).differentiableAt (by simp)).hasFDerivAt
    exact (h s).add ((h r).const_smul I)
  have hT : S (T z) ∈ e.val.target := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  have he (v : V) : B (I • v) = A v := by
    have h := chartRealMetric_rotate w e hT (T (hw.chartGradient s e z)) (T v)
    rw [← show T (I • hw.chartGradient s e z) = I • T (hw.chartGradient s e z) from rfl,
      ← show T (I • v) = I • T v from rfl, ← hr] at h
    simp only [chartRealMetric, realMetricPairing_apply, ContinuousLinearEquiv.symm_apply_apply,
      hw.chartGradient_pairing _ e hz] at h
    exact h
  have hi (v : V) : D (I • v) = I • D v := by
    have h := he (I • v)
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at h
    change (A (I • v) : ℂ) + I * (B (I • v) : ℂ) = I * ((A v : ℂ) + I * (B v : ℂ))
    rw [← h, he, ofReal_neg, mul_add, ← mul_assoc, I_mul_I, neg_one_mul, add_comm]
  let L : V →L[ℂ] ℂ := {
    toFun := D
    map_add' := map_add _
    map_smul' := fun c v ↦ by
      change D (c • v) = c • D v
      rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul, map_add, map_smul, map_smul, hi]
      simp only [add_smul, mul_smul, Complex.coe_smul]
    cont := D.continuous }
  have hd := (differentiableAt_iff_restrictScalars ℝ hD.differentiableAt).mpr
    ⟨L, hD.fderiv.symm⟩
  refine ⟨hd,fun v ↦ ?_⟩
  have h := hD.fderiv
  rw [hd.fderiv_restrictScalars ℝ] at h
  exact DFunLike.congr_fun h v

/-- Rotated gradients yield holomorphic coordinates. Unit pairings
identify the differential on the coordinate gradients. -/
theorem IsPositiveForm.holomorphic_of_rotated_gradients (hw : IsPositiveForm w)
    (s r : Fin d → FunR)
    (hrot : ∀ i (e : Chart n X) z, z ∈ e.val.target →
      hw.chartGradient (r i) e z = I • hw.chartGradient (s i) e z)
    (hu : ∀ i j x, hw.gradientPair (s i) (s j) x = if i = j then 1 else 0)
    (ho : ∀ i j x, hw.gradientPair (s i) (r j) x = 0) :
    let Z := fun x i ↦ (s i x : ℂ) + I * (r i x : ℂ)
    (∀ (e : Chart n X) z, z ∈ e.val.target → ContDiffAt ℂ ω (Z ∘ e.val.symm) z) ∧
    (∀ i (e : Chart n X) z, z ∈ e.val.target →
      fderiv ℂ (Z ∘ e.val.symm) z (hw.chartGradient (s i) e z) = Pi.single i 1) := by
  intro Z
  let F := fun (e : Chart n X) i y ↦ Z (e.val.symm y) i
  have hd (e : Chart n X) z (hz : z ∈ e.val.target) (i) : DifferentiableAt ℂ (F e i) z :=
    (differential hw (s i) (r i) e hz (hrot i e z hz)).1
  constructor
  · intro e z hz
    have h : DifferentiableOn ℂ (Z ∘ e.val.symm) e.val.target := fun y hy ↦
      (differentiableAt_pi.mpr (hd e y hy)).differentiableWithinAt
    exact (h.contDiffOn_of_finiteDimensional e.val.open_target).contDiffAt
      (e.val.open_target.mem_nhds hz)
  intro i e z hz
  change fderiv ℂ (fun y j ↦ F e j y) z _ = _
  rw [fderiv_pi (hd e z hz)]
  funext j
  change fderiv ℂ (F e j) z _ = _
  have h : fderiv ℂ (F e j) z (hw.chartGradient (s i) e z) =
      (hw.gradientPair (s j) (s i) (e.val.symm z) : ℂ) +
        I * (hw.gradientPair (r j) (s i) (e.val.symm z) : ℂ) := by
    rw [hw.gradientPair_apply _ _ e hz, hw.gradientPair_apply _ _ e hz]
    exact (differential hw (s j) (r j) e hz (hrot j e z hz)).2 _
  rw [h, hu, hw.gradientPair_comm (r j), ho]
  by_cases hj : j = i <;> simp [hj]

end LeanGeometry.Kahler
