module

public import LeanGeometry.MeanCurvatureFlow.Gaussian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of centered backward Gaussian weights -/

namespace LeanGeometry.GMT.MeanCurvatureFlow
open Set
open scoped InnerProductSpace
open LeanGeometry.Huisken1990

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth material immersion produces a smooth centered backward Gaussian
at all times strictly earlier than its pole. -/
public theorem contDiffOn_centeredBackwardGaussian (n : ℕ) (t₀ : ℝ) (y : E)
    {S : Set (ℝ × X)} {F : ℝ × X → E}
    (hF : ContDiffOn ℝ 1 F S) (ht : ∀ z ∈ S, z.1 < t₀) :
    ContDiffOn ℝ 1 (fun z ↦ backwardGaussian n t₀ (F z - y) z.1) S := by
  have hτ : ContDiffOn ℝ 1 (fun z : ℝ × X ↦ t₀ - z.1) S :=
    contDiffOn_const.sub contDiff_fst.contDiffOn
  have hτ0 : ∀ z ∈ S, t₀ - z.1 ≠ 0 := fun z hz ↦ (sub_pos.mpr (ht z hz)).ne'
  have hbase : ContDiffOn ℝ 1 (fun z : ℝ × X ↦ 4 * Real.pi * (t₀ - z.1)) S :=
    contDiffOn_const.mul hτ
  have hbase0 : ∀ z ∈ S, 4 * Real.pi * (t₀ - z.1) ≠ 0 :=
    fun z hz ↦ mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') (hτ0 z hz)
  have hsq : ContDiffOn ℝ 1 (fun z ↦ ‖F z - y‖ ^ 2) S :=
    (hF.sub contDiffOn_const).norm_sq ℝ
  change ContDiffOn ℝ 1 (fun z ↦ (4 * Real.pi * (t₀ - z.1)) ^ (-((n : ℝ) / 2)) *
    Real.exp (-‖F z - y‖ ^ 2 / (4 * (t₀ - z.1)))) S
  exact (hbase.rpow_const_of_ne hbase0).mul
    ((hsq.neg.div (contDiffOn_const.mul hτ)
      (fun z hz ↦ mul_ne_zero (by norm_num) (hτ0 z hz))).exp)


/-- The material-time derivative of the centered Gaussian follows the
actual material velocity, including any tangential component. -/
public theorem fderiv_centeredBackwardGaussian_time (n : ℕ) (t₀ : ℝ) (y : E)
    {S : Set (ℝ × X)} (hS : IsOpen S) {F : ℝ × X → E}
    (hF : ContDiffOn ℝ 1 F S) (ht : ∀ z ∈ S, z.1 < t₀)
    {t : ℝ} {x : X} (hz : (t,x) ∈ S) :
    fderiv ℝ (fun z ↦ backwardGaussian n t₀ (F z - y) z.1) (t,x) (1,0) =
      backwardGaussian n t₀ (F (t,x) - y) t *
        ((n : ℝ) / (2 * (t₀-t)) -
          ⟪F (t,x) - y, fderiv ℝ F (t,x) (1,0)⟫_ℝ / (2 * (t₀-t)) -
          ‖F (t,x) - y‖ ^ 2 / (4 * (t₀-t) ^ 2)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hFd := ((hF.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds hz)).hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ ↦ F (s,x) - y) (fderiv ℝ F (t,x) (1,0)) t :=
    (hFd.comp_hasDerivAt t hline).sub_const y
  have hkernel := hasDerivAt_backwardGaussian_path n (ht (t,x) hz) hpath
  have hψ := ((contDiffOn_centeredBackwardGaussian n t₀ y hF ht).differentiableOn one_ne_zero).differentiableAt
    (hS.mem_nhds hz)
  have hψpath : HasDerivAt (fun s ↦ backwardGaussian n t₀ (F (s,x) - y) s)
      (fderiv ℝ (fun z ↦ backwardGaussian n t₀ (F z - y) z.1) (t,x) (1,0)) t := by
    simpa only [Function.comp_def] using hψ.hasFDerivAt.comp_hasDerivAt t hline
  exact hψpath.unique hkernel

end LeanGeometry.GMT.MeanCurvatureFlow
